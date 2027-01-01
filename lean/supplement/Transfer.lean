import Counting

open Finset
noncomputable section
namespace Smooth

variable {ι κ α β γ : Type} [Fintype ι] [Fintype κ]

/-- Number of distinct values, with repeated labels counted once. -/
def vals [DecidableEq α] (f : ι → α) : ℕ := #(univ.image f)

theorem combine [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (x : ι → α) (y : κ → β) (z : ι × κ → γ) (F : α → β → γ)
    (h : ∀ i j, z (i,j) = F (x i) (y j)) : vals z ≤ vals x * vals y := by
  let s := univ.image x ×ˢ univ.image y
  have hs : univ.image z ⊆ s.image (fun a => F a.1 a.2) := by
    intro w hw
    obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x i, y j), mem_product.mpr
      ⟨mem_image_of_mem x (mem_univ i), mem_image_of_mem y (mem_univ j)⟩, (h i j).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

/-- An auxiliary integer in a bounded interval costs a constant factor. -/
theorem extra [DecidableEq α] [DecidableEq β] (x : ι → α) (z : ι → β)
    (C : ℕ) (F : α → ℤ → β) (h : ∀ i, ∃ d : ℤ, |d| ≤ C ∧ z i = F (x i) d) :
    vals z ≤ vals x * (2*C+1) := by
  let s := univ.image x ×ˢ Icc (-(C : ℤ)) C
  have hs : univ.image z ⊆ s.image (fun a => F a.1 a.2) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    obtain ⟨d, hd, he⟩ := h i
    exact mem_image.mpr ⟨(x i, d), mem_product.mpr
      ⟨mem_image_of_mem x (mem_univ i), mem_Icc.mpr (abs_le.mp hd)⟩, he.symm⟩
  refine (card_le_card hs).trans (card_image_le.trans_eq ?_)
  rw [show s.card = vals x * #(Icc (-(C : ℤ)) C) from card_product _ _, Int.card_Icc]
  congr 1
  omega

def cost (t : ℤ) := 2 * (t.natAbs + 2) + 1

/-- Rounding after scaling both coordinates preserves projection counts
up to a factor depending only on the integer slope. -/
theorem rounded (x y : ι → ℝ) (r : ℝ) (t : ℤ) :
    vals (fun i => ⌊r * y i⌋ + t * ⌊r * x i⌋) ≤
      vals (fun i => y i + (t : ℝ) * x i) * cost t := by
  apply extra _ _ (t.natAbs + 2) (fun u d => ⌊r * u⌋ + d)
  intro i
  let u := r * (y i + (t : ℝ)*x i)
  refine ⟨⌊r*y i⌋ + t * ⌊r*x i⌋ - ⌊u⌋, ?_, by dsimp [u]; ring⟩
  have err (a : ℝ) : |a - ⌊a⌋| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
    linarith [Int.lt_floor_add_one a]
  have ee : |(t : ℝ) * (r*x i - ⌊r*x i⌋)| ≤ |(t : ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (err _)
  have he : |(⌊r*y i⌋ : ℝ) + (t : ℝ) * ⌊r*x i⌋ - ⌊u⌋| ≤ |(t : ℝ)| + 2 := by
    have hu := abs_le.mp (err u)
    have hy := abs_le.mp (err (r*y i))
    have ht := abs_le.mp ee
    dsimp only [u] at hu ⊢
    rw [abs_le]
    constructor <;> linarith
  rw [Nat.cast_add, Int.natCast_natAbs, Nat.cast_ofNat]
  exact_mod_cast he

/-- Reduction in a cyclic group, including an optional common multiplier.
Recover the integer projection from the residue and a bounded quotient. -/
theorem reduced {p : ℕ} [NeZero p] (x y : ι → ℤ) (a : ZMod p) (t : ℤ) :
    vals (fun i => ((a * (y i : ZMod p)).val : ℤ) + t * (a * (x i : ZMod p)).val) ≤
      vals (fun i => y i + t*x i) * cost t := by
  apply extra _ _ (t.natAbs + 2) (fun (u : ℤ) d => ((a * (u : ZMod p)).val : ℤ) + p*d)
  intro i
  let X := a * (x i : ZMod p)
  let Y := a * (y i : ZMod p)
  let z : ℤ := Y.val + t * X.val
  have e : (z : ZMod p) = a * ((↑(y i + t*x i) : ZMod p)) := by
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, X, Y]
    ring
  have eq := Int.emod_add_mul_ediv z p
  have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  refine ⟨z / p, ?_, ?_⟩
  · have hb : |z| ≤ (|t|+1) * (p : ℤ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _),
        add_mul, one_mul, add_comm (|t| * _)]
      exact add_le_add (by exact_mod_cast Y.val_le)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast X.val_le) (abs_nonneg _))
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_nonneg hp.le, ← abs_mul, abs_of_nonneg hp.le, eq_sub_of_add_eq' eq]
    refine (abs_sub _ _).trans ?_
    have hr : |z % (p : ℤ)| ≤ p := by
      rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
      exact (Int.emod_lt_of_pos _ hp).le
    rw [Nat.cast_add, Int.natCast_natAbs, Nat.cast_ofNat]
    nlinarith
  · rw [← e, ZMod.val_intCast]
    exact eq.symm

theorem separate (x : ι → ℝ) (hx : Function.Injective x) :
    ∃ r : ℝ, Function.Injective (fun i => ⌊r * x i⌋) := by
  obtain ⟨m, hm⟩ := (Set.finite_range (fun ij : ι × ι =>
      1 / |x ij.1 - x ij.2|)).bddAbove
  refine ⟨m, ?_⟩
  intro i j he
  by_contra hn
  have hd : 0 < |x i - x j| := abs_pos.mpr (sub_ne_zero.mpr (hx.ne hn))
  have hi : 1 / |x i - x j| ≤ m := hm (Set.mem_range_self (i,j))
  have hb := (div_le_iff₀ hd).mp hi
  have hm0 := (div_pos zero_lt_one hd).le.trans hi
  rw [← abs_of_nonneg hm0, ← abs_mul, mul_sub] at hb
  have fl := Int.floor_le (m*x i)
  have fu := Int.lt_floor_add_one (m*x i)
  change ⌊m*x i⌋ = ⌊m*x j⌋ at he
  rw [he] at fl fu
  apply hb.not_gt
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le (m*x j), Int.lt_floor_add_one (m*x j)]

theorem largePrime (x : ι → ℤ) (hx : Function.Injective x) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ Function.Injective (fun i => (x i : ZMod p)) := by
  let f (ij : ι × ι) := (x ij.2 - x ij.1).natAbs
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (B + univ.sup f + 1)
  refine ⟨p, hpr, by omega, ?_⟩
  intro i j he
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hu : (x j - x i).natAbs ≤ univ.sup f := le_sup (f := f) (mem_univ (i,j))
  by_contra hn
  have := Int.natAbs_le_of_dvd_ne_zero h (sub_ne_zero.mpr (hx.ne (Ne.symm hn)))
  omega

def projected {B : ℕ} (g : Fin B → Fin B) (t : ℤ) :=
  vals (fun i => ((g i).val : ℤ) + t * i.val)

/-- Pick one witness per digit and overwrite the height at zero. -/
theorem select {B : ℕ} [NeZero B] (x y : ι → ℤ)
    (h : ∀ b : ZMod B, ∃ i, (x i : ZMod B) = b) :
    ∃ g : Fin B → Fin B, g 0 = 0 ∧
      ∀ t : ℤ, projected g t ≤ vals (fun i => y i + t*x i) * cost t + 1 := by
  choose j hj using h
  let f (i : Fin B) := j i.val
  let g (i : Fin B) : Fin B :=
    if i = 0 then 0 else ⟨(y (f i) : ZMod B).val, ZMod.val_lt _⟩
  refine ⟨g, by simp [g], fun t => ?_⟩
  let z (i : ι) := ((y i : ZMod B).val : ℤ) + t * (x i : ZMod B).val
  have hz : vals z ≤ vals (fun i => y i + t*x i) * cost t := by
    simpa only [one_mul] using reduced x y (1 : ZMod B) t
  have sub : (univ.image fun i => ((g i).val : ℤ) + t * i.val) ⊆ insert 0 (univ.image z) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    by_cases hi : i = 0
    · simp [hi, g]
    · apply mem_insert_of_mem
      refine mem_image.mpr ⟨f i, mem_univ _, ?_⟩
      simp only [z, g, ite_eq_right hi, f, hj, ZMod.val_natCast_of_lt i.isLt]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hz))

/-- Finite transfer to a total graph. One graph works for all integer slopes,
with an explicit loss independent of the original coordinates. -/
theorem fill {B : ℕ} [NeZero B] (x y : ι → ℝ) (hx : Function.Injective x)
    (hB : B = 8 * Fintype.card ι) (n : ℕ) (hn : 15^n * B < 16^n) :
    ∃ g : Fin B → Fin B, g 0 = 0 ∧ ∀ t : ℤ,
      projected g t ≤ vals (fun i => y i + (t : ℝ)*x i) * cost t ^ 3 * n + 1 := by
  obtain ⟨r, hr⟩ := separate x hx
  let X i := ⌊r * x i⌋
  let Y i := ⌊r * y i⌋
  obtain ⟨p, hp, hpB, hpX⟩ := largePrime X hr B
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := occupy _ hpX hB hpB
  obtain ⟨c, hc, hcov⟩ := translates _ ha n hn
  let U (i : ι) := ((a * (X i : ZMod p)).val : ℤ)
  let V (i : ι) := ((a * (Y i : ZMod p)).val : ℤ)
  let W (b : c) := (b.val.val : ℤ)
  let u (z : ι × c) := U z.1 + W z.2
  let v (z : ι × c) := V z.1
  have full (b : ZMod B) : ∃ z, (u z : ZMod B) = b := by
    obtain ⟨d, hd, he⟩ := hcov b
    obtain ⟨i, _, hi⟩ := mem_image.mp he
    refine ⟨(i, ⟨d, hd⟩), ?_⟩
    simp only [u, U, W, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (congrArg (· + d) hi).trans (sub_add_cancel b d)
  obtain ⟨g, hg, hproj⟩ := select u v full
  refine ⟨g, hg, fun t => (hproj t).trans (Nat.succ_le_succ ?_)⟩
  have hv : vals (fun i => V i + t*U i) ≤
      vals (fun i => y i + (t : ℝ)*x i) * cost t * cost t :=
    (reduced X Y a t).trans (Nat.mul_le_mul_right _ (rounded x y r t))
  have hw : vals W ≤ n := card_image_le.trans (by rw [card_univ, Fintype.card_coe]; exact hc)
  have hc' := combine (fun i => V i + t*U i) W (fun z => v z + t*u z)
    (fun z w => z + t*w) (by intro i j; dsimp only [v,u]; ring)
  refine (Nat.mul_le_mul_right _ (hc'.trans (Nat.mul_le_mul hv hw))).trans_eq ?_
  ring

#print axioms fill

end Smooth
