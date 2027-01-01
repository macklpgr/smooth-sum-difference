import MeshLimit
import Entropy
import Digits

open Filter Finset
noncomputable section
namespace Smooth.Scheme
variable (s : Scheme)

theorem costly {B : ℕ} (h : 3 ≤ B) :
    Real.log (2 * (↑(B * (2*(B^2+B)+2) : ℕ) : ℝ)) ≤ 6 * Real.log B := by
  have hB : 3 ≤ (B : ℝ) := by exact_mod_cast h
  have hp : 0 < (B : ℝ) := by linarith
  push_cast
  have hc : (3:ℝ)^3 ≤ (B:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hB _
  have ha : 2*(2*((B:ℝ)^2+B)+2) ≤ 12 * (B:ℝ)^2 := by nlinarith
  have hh : 2 * ((B:ℝ)*(2*((B:ℝ)^2+B)+2)) ≤ (B:ℝ)^6 := by
    calc
      _ ≤ 12 * (B:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left ha hp.le]
      _ ≤ (B:ℝ)^3 * (B:ℝ)^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  simpa using Real.log_le_log (by positivity) hh

theorem fraction {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hd : 12 ≤ δ*s.b j) :
    ((grid s.b s.g j).large (s.b j) : ℝ) * 6 ≤ δ * s.P j := by
  obtain _ | j := j
  · omega
  have hv := rare_large s.g s.mono (fun _ => NeZero.pos _) j
  let B := s.b (j+1)
  let G := grid s.b s.g (j+1)
  have hb : (3:ℝ) ≤ B := s.three _
  have h : (B:ℝ)^2 * G.large B ≤ ((B:ℝ)+1) * G.size := by exact_mod_cast hv
  change _ ≤ δ * (G.size:ℝ)
  change 12 ≤ δ*(B:ℝ) at hd
  apply (mul_le_mul_iff_right₀ (show 0 < (B:ℝ)^2 by positivity)).mp
  have h1 : 6*((B:ℝ)+1) ≤ δ*(B:ℝ)^2 := by nlinarith
  change (B:ℝ)^2 * ((G.large B:ℝ)*6) ≤ _
  linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) G.size)]

def Cheap (t : ℤ) (q : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ᶠ j : ℕ in atTop,
    12 ≤ δ * s.b j ∧
    Real.log (2 * (projected (s.g (j+1)) t : ℝ)) ≤ (q - δ) * Real.log (s.b (j+1))

theorem increment (t : ℤ) (q δ : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hd : 12 ≤ δ*s.b j)
    (hl : Real.log (2 * (projected (s.g (j+1)) t : ℝ)) ≤ (q - δ) * Real.log (s.b (j+1))) :
    (∑ i, bill s.g t (j+1) i) / s.P (j+1) ≤
      (∑ i, bill s.g t j i) / s.P j + q * Real.log (s.b (j+1)) := by
  let G := grid s.b s.g j
  let B := s.b (j+1)
  let L := Real.log B
  have hb := s.three (j+1)
  have hp : 0 < (B:ℝ) := by dsimp [B]; linarith
  have hn : 0 ≤ L := Real.log_nonneg (by dsimp [B]; linarith)
  have hc : 0 ≤ (q-δ)*L := by
    apply le_trans _ hl
    apply Real.log_nonneg
    have he : 1 ≤ projected (s.g (j+1)) t := by
      change 0 < projected (s.g (j+1)) t
      unfold projected vals
      apply card_pos.mpr
      exact image_nonempty.mpr ⟨0, mem_univ _⟩
    linarith [show (1:ℝ) ≤ projected (s.g (j+1)) t by exact_mod_cast he]
  let f (x : G.Cell) := bill s.g t j x + (q-δ)*L +
    (high (s.b j) (G.slope x) : ℝ) * (6*L)
  have stepBound (x : G.Cell) (i : Fin B) : bill s.g t (j+1) (x,i) ≤ f x := by
    change bill s.g t j x + Real.log (2 * (↑(if (G.slope x).natAbs ≤ B then
      projected (s.g (j+1)) t else B * (2*(B^2+B)+2)) : ℝ)) ≤ _
    unfold f
    split
    · exact (add_le_add le_rfl hl).trans (le_add_of_nonneg_right (by positivity))
    · rename_i h
      have h' : s.b j < (G.slope x).natAbs :=
        lt_of_le_of_lt (s.mono (Nat.le_succ j)) (lt_of_not_ge h)
      rw [high, ite_eq_left h', Nat.cast_one, one_mul]
      exact add_le_add (le_add_of_nonneg_right hc) (costly (s.big _))
  have sumBound : (∑ x, f x) ≤ (∑ x, bill s.g t j x) + s.P j * (q*L) := by
    have hf := mul_le_mul_of_nonneg_right (s.fraction hj hd) hn
    unfold f
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← sum_mul, ← Nat.cast_sum]
    change _ + s.P j * _ + (G.large (s.b j) : ℝ) * _ ≤ _
    change (G.large (s.b j) : ℝ) * 6 * L ≤ _ at hf
    linarith
  have total : (∑ i, bill s.g t (j+1) i) ≤
      (B:ℝ) * ((∑ i, bill s.g t j i) + s.P j * (q*L)) := by
    let u : G.Cell × Fin B → ℝ := fun z => bill s.g t (j+1) z
    change (∑ z, u z) ≤ _
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sumBound hp.le)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    refine (sum_le_sum (g := fun _ => f x) fun i _ => stepBound x i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_iff₀ (s.pos _), step]
  refine total.trans_eq ?_
  change _ = (_ / s.P j + q*L) * (s.P j * (B:ℝ))
  have := s.pos j
  field_simp

theorem total_bill (t : ℤ) (q : ℝ) (hq : s.Cheap t q) :
    ∃ C : ℝ, ∀ᶠ j in atTop,
      (∑ i, bill s.g t j i) / s.P j ≤ C + q * Real.log (s.P j) := by
  obtain ⟨δ, _, he⟩ := hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop 1))
  refine ⟨(∑ i, bill s.g t N i) / s.P N - q * Real.log (s.P N), ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  induction j, hj using Nat.le_induction with
  | base => rw [sub_add_cancel]
  | succ j hj ih =>
    obtain ⟨⟨hd,hl⟩,hj'⟩ := hN j hj
    refine (s.increment t q δ j hj' hd hl).trans ?_
    have hb := s.three (j+1)
    rw [step, Real.log_mul (s.pos _).ne' (by linarith)]
    linarith

#print axioms total_bill
end Smooth.Scheme
