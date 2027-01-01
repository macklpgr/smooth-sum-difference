import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace Smooth

/-- Transpose the incidence table and choose a column no worse than the bound. -/
theorem thin_column {α β : Type} [Fintype β] [Nonempty β]
    (s : Finset α) (R : α → β → Prop) [∀ i a, Decidable (R i a)]
    (m n : ℕ) (h : ∀ i ∈ s, m * #{a | R i a} ≤ n * Fintype.card β) :
    ∃ a, m * #{i ∈ s | R i a} ≤ n * s.card := by
  have he : ∑ a, #{i ∈ s | R i a} = ∑ i ∈ s, #{a | R i a} := by
    have cnt {γ : Type} (u : Finset γ) (q : γ → Prop) [DecidablePred q] :
        #(u.filter q) = ∑ x ∈ u, if q x then 1 else 0 := by simp
    simp only [cnt]
    exact sum_comm
  have hs : ∑ a, m * #{i ∈ s | R i a} ≤ ∑ _ : β, n * s.card := by
    rw [← mul_sum, he, mul_sum]
    refine le_trans (sum_le_sum h) ?_
    simp only [sum_const, smul_eq_mul, card_univ]
    exact le_of_eq (by ring)
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨a, ha⟩

/-- Two equal residues force the difference of the field representatives to
be a small multiple of the radix. Each such multiple costs at most one scalar. -/
theorem collision {p B : ℕ} [Fact p.Prime] [NeZero B] (x y : ZMod p) (h : x ≠ y) :
    #{a : ZMod p | ((a*x).val : ZMod B) = ((a*y).val : ZMod B)} ≤ 2*(p/B)+1 := by
  let d (a : ZMod p) : ℤ := ((a*x).val : ℤ) - (a*y).val
  let k (a : ZMod p) : ℤ := d a / B
  have step (a : ZMod p) (ha : ((a*x).val : ZMod B) = ((a*y).val : ZMod B)) :
      (B : ℤ) * k a = d a := by
    have e := congrArg ZMod.val ha
    rw [ZMod.val_natCast, ZMod.val_natCast] at e
    have ee : d a % (B : ℤ) = 0 := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      exact_mod_cast e
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ee)
  let u := (↑(p/B) : ℤ)
  have bd : (p : ℤ) < (B : ℤ) * (u+1) := by
    have e := Nat.mod_add_div p B
    have f := Nat.mod_lt p (NeZero.pos B)
    dsimp [u]
    rw [mul_add, mul_one]
    exact_mod_cast (show p < B*(p/B)+B by omega)
  calc
    _ ≤ #(Icc (-u) u) := by
      apply card_le_card_of_injOn k
      · intro a ha
        have eq := step a (mem_filter.mp ha).2
        have hx := (a*x).val_lt
        have hy := (a*y).val_lt
        have hb : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
        dsimp [d] at eq
        apply mem_Icc.mpr
        constructor
        · by_contra! hlt
          have := mul_le_mul_of_nonneg_left (show k a ≤ -(u+1) by omega) hb.le
          rw [eq, mul_neg] at this
          omega
        · by_contra! hlt
          have := mul_le_mul_of_nonneg_left (show u+1 ≤ k a by omega) hb.le
          rw [eq] at this
          omega
      · intro a ha b hb e
        have eq : d a = d b := by rw [← step a (mem_filter.mp ha).2,
          ← step b (mem_filter.mp hb).2, e]
        have eq' := congrArg (fun z : ℤ => (z : ZMod p)) eq
        simp only [d, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ← mul_sub] at eq'
        exact mul_right_cancel₀ (sub_ne_zero.mpr h) eq'
    _ = _ := by rw [Int.card_Icc]; dsimp [u]; omega

/-- Use a radix eight times the population. At least half the points can
be made free of collisions by one common field multiplier. -/
theorem occupy {ι : Type} [Fintype ι] {p B : ℕ} [Fact p.Prime] [NeZero B]
    (x : ι → ZMod p) (hx : Function.Injective x)
    (hB : B = 8 * Fintype.card ι) (hp : B ≤ p) :
    ∃ a : ZMod p, B ≤ 16 * #(univ.image fun i => ((a*x i).val : ZMod B)) := by
  classical
  let f (a : ZMod p) (i : ι) : ZMod B := (a*x i).val
  let bad (i : ι) (a : ZMod p) := ∃ j, j ≠ i ∧ f a i = f a j
  have bound (i : ι) (_ : i ∈ univ) :
      2 * #{a | bad i a} ≤ 1 * Fintype.card (ZMod p) := by
    let A (j : ι) := univ.filter fun a => f a i = f a j
    have sub : univ.filter (bad i) ⊆ (univ.erase i).biUnion A := by
      intro a ha
      obtain ⟨j, hj, e⟩ := (mem_filter.mp ha).2
      exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, e⟩⟩
    have hcard : #{a | bad i a} ≤ Fintype.card ι * (2*(p/B)+1) := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _ ∈ univ.erase i, (2*(p/B)+1) := by
          apply sum_le_sum
          intro j hj
          exact collision _ _ (hx.ne (mem_erase.mp hj).1.symm)
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq card_univ)
    rw [ZMod.card]
    have hdiv := Nat.mul_div_le p B
    have e := congrArg (fun z : ℕ => z * (p/B)) hB
    nlinarith
  obtain ⟨a, ha⟩ := thin_column univ bad 2 1 bound
  let good := univ.filter fun i => ¬bad i a
  have hg : good.card + #{i | bad i a} = Fintype.card ι := by
    rw [add_comm, card_filter_add_card_filter_not, card_univ]
  have hi : Set.InjOn (f a) ↑good := by
    intro i hi j _ he
    by_contra hne
    exact (mem_filter.mp hi).2 ⟨j, Ne.symm hne, he⟩
  have hl : good.card ≤ #(univ.image (f a)) := by
    rw [← card_image_iff.mpr hi]
    exact card_le_card (image_subset_image (subset_univ _))
  rw [card_univ] at ha
  refine ⟨a, ?_⟩
  change B ≤ 16 * #(univ.image (f a))
  omega

/-- Greedy cover, with the size of the uncovered portion tracked integrally. -/
theorem translates {B : ℕ} [NeZero B] (s : Finset (ZMod B))
    (hs : B ≤ 16 * s.card) (n : ℕ) (hn : 15^n * B < 16^n) :
    ∃ c : Finset (ZMod B), c.card ≤ n ∧ ∀ x, ∃ a ∈ c, x - a ∈ s := by
  classical
  have step (u : Finset (ZMod B)) :
      ∃ a : ZMod B, 16 * #{x ∈ u | x - a ∉ s} ≤ 15 * u.card := by
    refine thin_column u (fun x a => x - a ∉ s) 16 15 ?_
    intro x _
    have h : #{a | x - a ∉ s} ≤ #(univ \ s) := by
      apply card_le_card_of_injOn (fun a => x - a)
      · intro a ha
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
      · exact fun _ _ _ _ e => sub_right_inj.mp e
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card] at h
    rw [ZMod.card]
    omega
  have aux (m : ℕ) : ∃ c u : Finset (ZMod B), c.card ≤ m ∧
      16^m * u.card ≤ 15^m * B ∧ ∀ x, x ∈ u ∨ ∃ a ∈ c, x - a ∈ s := by
    induction m with
    | zero => exact ⟨∅, univ, by simp, by simp [ZMod.card], by simp⟩
    | succ m ih =>
      obtain ⟨c, u, hc, hu, hcu⟩ := ih
      obtain ⟨a, ha⟩ := step u
      refine ⟨insert a c, u.filter fun x => x - a ∉ s,
        (card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_, ?_⟩
      · rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left _ ha).trans (by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hu)
      · intro x
        rcases hcu x with hx | ⟨b, hb, hxb⟩
        · by_cases h : x - a ∈ s
          · exact Or.inr ⟨a, mem_insert_self _ _, h⟩
          · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
        · exact Or.inr ⟨b, mem_insert_of_mem hb, hxb⟩
  obtain ⟨c, u, hc, hu, hcu⟩ := aux n
  refine ⟨c, hc, fun x => (hcu x).resolve_left fun hx => ?_⟩
  exact hn.not_ge ((Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨x, hx⟩)).trans hu)

end Smooth
