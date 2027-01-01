import MeshLimit
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Topology
noncomputable section
namespace Smooth

def Modulus (F L : ℝ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ h : ℝ, 0 < h → h < δ →
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |x-y| ≤ h →
      |F x - F y| ≤ C * h * Real.log (2/h) * L (1/h)

namespace Scheme

variable (s : Scheme)

def Slow : Prop := ∀ᶠ j in atTop, s.b j ≤ j

theorem cap_le {j : ℕ} (h : s.b j ≤ j) : s.cap j ≤ (j:ℝ)^5 := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr h) _) (by positivity)

theorem continuous (hs : s.Slow) : ContinuousOn s.F (Set.Icc 0 1) := by
  have ht : Tendsto (fun j : ℕ => 7 * ((j:ℝ)^5 / 2^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 5
      (by norm_num : (1:ℝ) < 2)).const_mul 7
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨j,hb,hj,he⟩ := (hs.and ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (half_pos hε))))).exists
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hc := s.cap_nn j
  have small : (3*s.cap j + 4) / s.P j < ε/2 := by
    refine lt_of_le_of_lt (div_le_div₀ (by positivity) (show 3*s.cap j+4 ≤ 7*(j:ℝ)^5 by
      linarith [s.cap_le hb, one_le_pow₀ hj' (n := 5)]) (by positivity)
      (s.grows j)) ?_
    rwa [mul_div_assoc]
  refine ⟨ε/2 / (s.cap j+1), by positivity, ?_⟩
  intro x hx hd
  rw [Real.dist_eq] at hd ⊢
  have hh := (lt_div_iff₀ (by positivity : 0 < s.cap j + 1)).mp hd
  exact (s.osc j hx hy le_rfl).trans_lt (by linarith [abs_nonneg (x-y)])

theorem increasing : Monotone s.P := by
  apply monotone_nat_of_le_succ
  intro j
  rw [step]
  exact le_mul_of_one_le_right (s.pos _).le (by linarith [s.three (j+1)])

theorem crossing (u : ℝ) (hu : 1 < u) :
    ∃ j : ℕ, s.P j < u ∧ u ≤ s.P (j+1) := by
  have ex : ∃ j, u ≤ s.P j := by
    obtain ⟨j,hj⟩ := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop u) |>.exists
    exact ⟨j, hj.trans (s.grows j)⟩
  have h := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero => rw [e, start] at h; exact (hu.not_ge h).elim
  | succ j =>
    rw [e] at h
    exact ⟨j, lt_of_not_ge (Nat.find_min ex (by omega)), h⟩

theorem modulus (L : ℝ → ℝ) (hm : MonotoneOn L (Set.Ici 1))
    (C : ℝ) (hc : 0 < C)
    (hs : ∀ᶠ j : ℕ in atTop, (s.b (j+1) : ℝ)^4 ≤ C * L (2^j)) :
    Modulus s.F L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp := s.pos N
  refine ⟨8*C/Real.log 2, by positivity, 1/s.P N, by positivity, ?_⟩
  intro h hh hδ x hx y hy hd
  have hu : s.P N < 1/h := by
    rw [lt_div_iff₀ hh, mul_comm]
    exact (lt_div_iff₀ hp).mp hδ
  have hu' : 1 < 1/h := lt_of_le_of_lt (by simpa using s.increasing (Nat.zero_le N)) hu
  obtain ⟨j,hj,hj'⟩ := s.crossing _ hu'
  have hn : N ≤ j := by
    by_contra! hnj
    exact hu.not_ge (hj'.trans (s.increasing hnj))
  have hl : (2:ℝ)^j ≤ 1/h := (s.grows j).trans hj.le
  have hb := (hN j hn).trans (mul_le_mul_of_nonneg_left
    (hm (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hu'.le hl) hc.le)
  have logj : ((j:ℝ)+1) * Real.log 2 ≤ Real.log (2/h) := by
    have ht := Real.log_le_log (by positivity) (show (2:ℝ)^(j+1) ≤ 2/h by
      rw [pow_succ']; simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at ht
    exact ht
  have hcap : 1 ≤ s.cap (j+1) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast Nat.succ_pos j
    · exact one_le_pow₀ (by linarith [s.three (j+1)])
  have hr : 1/s.P (j+1) ≤ h := by
    rw [div_le_iff₀ (s.pos _), mul_comm]
    exact (div_le_iff₀ hh).mp hj'
  refine (s.osc (j+1) hx hy hd).trans ?_
  calc
    _ ≤ 8 * h * s.cap (j+1) := by
      rw [div_eq_mul_one_div (3*s.cap (j+1)+4)]
      nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 3*s.cap (j+1)+4 by linarith)]
    _ ≤ 8 * h * (Real.log (2/h) / Real.log 2 * (C * L (1/h))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold cap
      push_cast
      exact mul_le_mul ((le_div_iff₀ h2).mpr logj) hb (by positivity)
        (le_trans (by positivity) ((le_div_iff₀ h2).mpr logj))
    _ = _ := by ring

#print axioms continuous
#print axioms modulus
end Scheme
end Smooth
