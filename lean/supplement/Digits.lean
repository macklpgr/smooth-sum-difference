import Transfer

open Finset
noncomputable section
namespace Smooth

/-- Encode a Cartesian power as another real configuration. The first
coordinate stays injective. No injectivity of projected coordinates is needed. -/
theorem amplify {ι : Type} [Fintype ι] (x y : ι → ℝ) (hx : Function.Injective x) (k : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (u v : κ → ℝ), Fintype.card κ = Fintype.card ι ^ k ∧
      Function.Injective u ∧ ∀ t : ℝ,
      vals (fun i => v i + t*u i) ≤ vals (fun i => y i + t*x i) ^ k := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, by simp,
      fun i j _ => Subsingleton.elim i j, fun t => ?_⟩
    exact card_image_le.trans (by simp)
  | succ k ih =>
    obtain ⟨κ, inst, u, v, hc, hu, hv⟩ := ih
    let bad (s : (ι × ι) × (κ × κ)) :=
      (u s.2.2 - u s.2.1) / (x s.1.1 - x s.1.2)
    obtain ⟨a, ha⟩ := (Set.finite_range bad).exists_notMem
    refine ⟨ι × κ, inferInstance, fun z => a*x z.1 + u z.2, fun z => a*y z.1 + v z.2,
      by rw [Fintype.card_prod, hc, pow_succ'], ?_, fun t => ?_⟩
    · rintro ⟨i,l⟩ ⟨j,m⟩ e
      change a*x i + u l = a*x j + u m at e
      by_cases h : i = j
      · subst j
        rw [hu (add_left_cancel e)]
      · exfalso
        apply ha
        refine ⟨((i,j),(l,m)), (div_eq_iff (sub_ne_zero.mpr (hx.ne h))).mpr ?_⟩
        linarith
    · rw [pow_succ']
      refine (combine (fun i => y i + t*x i) (fun l => v l + t*u l) _
        (fun b c => a*b + c) ?_).trans (Nat.mul_le_mul_left _ (hv t))
      intro i l
      ring

/-- A linear overhead and a single extra value fit in any exponential slack. -/
theorem absorb (M R C : ℝ) (hM : 1 ≤ M) (hR : M < R) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ M^k * C * k + 1 ≤ R^k := by
  have hm : 0 < M := by linarith
  let d := R/M - 1
  have hd : 0 < d := sub_pos.mpr ((one_lt_div hm).mpr hR)
  obtain ⟨l, hl⟩ := exists_nat_gt (2*C / d^2)
  let n := l + N
  have hl' : 2*C ≤ (n : ℝ) * d^2 :=
    (div_le_iff₀ (by positivity : 0 < d^2)).mp
      (hl.le.trans (Nat.cast_le.mpr (Nat.le_add_right l N)))
  refine ⟨n*2, by dsimp [n]; omega, ?_⟩
  have hb := one_add_mul_le_pow (show -2 ≤ d by linarith) n
  have hb' : (1 + (n : ℝ) * d)^2 ≤ (R/M)^(n*2) := by
    rw [pow_mul, show R/M = 1 + d by dsimp [d]; ring]
    exact pow_le_pow_left₀ (by positivity) hb _
  have e : C * (↑(n*2) : ℝ) + 1 ≤ (R/M)^(n*2) := by
    refine le_trans ?_ hb'
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le]
  rw [div_pow, le_div_iff₀ (by positivity)] at e
  nlinarith only [e, one_le_pow₀ hM (n := n*2)]

theorem rounds (D : ℕ) : ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
    15^(c*k) * (8*D^k) < 16^(c*k) := by
  obtain ⟨c, hc, h⟩ := absorb 15 16 (↑(8*D) : ℝ) (by norm_num) (by norm_num) 1
  have h' : 15^c * (8*D) * c + 1 ≤ 16^c := by exact_mod_cast h
  have h'' : 15^c * (8*D) < 16^c :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hc) h'
  refine ⟨c, fun k hk => ?_⟩
  have hh := Nat.pow_lt_pow_left h'' (show k ≠ 0 by omega)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hh
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.le_self_pow (by omega : k ≠ 0) 8))) hh

/-- The two counts in the definition of the paper's finite exponent. -/
def D (s : Finset (ℝ × ℝ)) := #(s.image Prod.fst)

def output (s : Finset (ℝ × ℝ)) (t : ℤ) := s.image fun p => p.2 + (t : ℝ)*p.1

def M (T : Finset ℤ) (s : Finset (ℝ × ℝ)) := T.sup fun t => #(output s t)

theorem output_le (s : Finset (ℝ × ℝ)) {T : Finset ℤ} {t : ℤ} (ht : t ∈ T) :
    #(output s t) ≤ M T s := le_sup (f := fun u => #(output s u)) ht

def ratios (T : Finset ℤ) : Set ℝ :=
  {z | ∃ s : Finset (ℝ × ℝ), 1 < D s ∧ z = Real.log (M T s) / Real.log (D s)}

def d (T : Finset ℤ) := sInf (ratios T)

/-- Restrict to one pair at each distinct first coordinate. -/
theorem representatives (s : Finset (ℝ × ℝ)) (T : Finset ℤ) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → ℝ), Fintype.card ι = D s ∧
      Function.Injective x ∧ ∀ t ∈ T, vals (fun i => y i + (t : ℝ)*x i) ≤ M T s := by
  let A := s.image Prod.fst
  have pick (i : A) : ∃ y : ℝ, (i.val, y) ∈ s := by
    obtain ⟨⟨a,b⟩, h, e⟩ := mem_image.mp i.property
    exact ⟨b, by rw [← e]; exact h⟩
  choose y hy using pick
  refine ⟨A, inferInstance, Subtype.val, y, Fintype.card_coe _, Subtype.val_injective, ?_⟩
  intro t ht
  refine le_trans ?_ (output_le s ht)
  unfold vals output
  apply card_le_card
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨(i.val, y i), hy i, rfl⟩

theorem near (T : Finset ℤ) (hT : T.Nonempty) (q : ℝ) (hq : d T < q) :
    ∃ s : Finset (ℝ × ℝ), 1 < D s ∧ 1 ≤ M T s ∧ 0 < q ∧ (M T s : ℝ) < (D s : ℝ)^q := by
  have hne : (ratios T).Nonempty := by
    refine ⟨_, {(0,0), (1,0)}, ?_, rfl⟩
    simp [D]
  obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne hq
  have hs' : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp [D] at hs
  have hm : 1 ≤ M T s := by
    obtain ⟨t, ht⟩ := hT
    refine le_trans ?_ (output_le s ht)
    exact card_pos.mpr (image_nonempty.mpr hs')
  have hM : (1 : ℝ) ≤ M T s := by exact_mod_cast hm
  have hD : (1 : ℝ) < D s := by exact_mod_cast hs
  have hd := Real.log_pos hD
  have hp := (div_lt_iff₀ hd).mp he
  refine ⟨s, hs, hm, lt_of_le_of_lt (div_nonneg (Real.log_nonneg hM) hd.le) he, ?_⟩
  have hd0 : (0 : ℝ) < D s := by linarith
  apply (Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos hd0 _)).mp
  rwa [Real.log_rpow hd0]

/-- Section 4, Filling every digit. The lower cutoff L is arbitrary. -/
theorem digits (T : Finset ℤ) (hT : T.Nonempty) (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ (B : ℕ) (_ : NeZero B) (g : Fin B → Fin B), L < B ∧ g 0 = 0 ∧
      ∀ t ∈ T, (projected g t : ℝ) ≤ (B : ℝ) ^ (d T + ε) := by
  let q := d T + ε
  obtain ⟨s, hs, hm, hq, hR⟩ := near T hT q (lt_add_of_pos_right _ hε)
  obtain ⟨ι, inst, x, y, hc, hx, hy⟩ := representatives s T
  obtain ⟨c, hrounds⟩ := rounds (D s)
  let C := (T.sup fun t => cost t ^ 3) * c
  obtain ⟨k, hk, hbound⟩ := absorb _ _ C (by exact_mod_cast hm) hR (L+1)
  let B := 8 * D s ^ k
  have hL : L < B := by
    have hu := Nat.pow_le_pow_left (show 2 ≤ D s from hs) k
    have hl := Nat.lt_two_pow_self (n := k)
    dsimp [B]
    omega
  let nz : NeZero B := ⟨by omega⟩
  obtain ⟨κ, inst', u, v, hu, hi, hv⟩ := amplify x y hx k
  have hB : B = 8 * Fintype.card κ := by rw [hu, hc]
  obtain ⟨g, hg, hg'⟩ := fill u v hi hB (c*k) (hrounds k (by omega))
  refine ⟨B, nz, g, hL, hg, fun t ht => ?_⟩
  have hproj := (hv t).trans (Nat.pow_le_pow_left (hy t ht) k)
  have hct : cost t ^ 3 ≤ T.sup (fun u => cost u ^ 3) := le_sup (f := fun u => cost u ^ 3) ht
  have hcount : projected g t ≤ M T s ^ k * C * k + 1 := by
    refine (hg' t).trans (Nat.succ_le_succ ?_)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hproj hct)).trans_eq (by dsimp [C]; ring)
  refine (Nat.cast_le.mpr hcount).trans ?_
  push_cast
  refine hbound.trans ?_
  have hD : (0 : ℝ) ≤ D s := by positivity
  rw [← Real.rpow_mul_natCast hD, mul_comm, Real.rpow_natCast_mul hD]
  apply Real.rpow_le_rpow (by positivity) _ hq.le
  exact_mod_cast (show D s ^ k ≤ B by dsimp [B]; omega)

#print axioms digits

end Smooth
