import Regularity

open Filter Topology
noncomputable section
namespace Smooth.Scheme
variable (s : Scheme)

theorem at_vertex (j k : ℕ) : s.F (k / s.P j) = s.V j k := by
  have stepV (n l : ℕ) : s.V (n+1) (s.b (n+1)*l) = s.V n l := by
    have hp : 0 < (s.b (n+1) : ℝ) := by linarith [s.three (n+1)]
    rw [V, V, preserve s.g s.gz, step, Int.cast_mul, Int.cast_natCast]
    field_simp
  have stable (n : ℕ) (hn : j ≤ n) :
      ∃ l : ℕ, s.P n * (k / s.P j) = l ∧ s.V n l = s.V j k := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨k, mul_div_cancel₀ _ (s.pos _).ne', rfl⟩
    | succ n _ ih =>
      obtain ⟨l,he,hv⟩ := ih
      refine ⟨s.b (n+1)*l, ?_, (stepV n l).trans hv⟩
      rw [step, mul_comm (s.P n), mul_assoc, he, Nat.cast_mul]
  have ht : Tendsto (fun n => s.approx n (k / s.P j)) atTop (𝓝 (s.V j k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    obtain ⟨l,he,hv⟩ := stable n hn
    simp only [approx, idx, he, Nat.floor_natCast, hv]
  exact ht.limsup_eq

def polygon (j : ℕ) (x : ℝ) :=
  let k := s.idx j x
  s.V j k + (s.P j*x-k) * (s.V j (k+1) - s.V j k)

/-- The closed-cell formula includes the shared right vertex. -/
theorem on_cell (j k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (k / s.P j) (((k:ℝ)+1) / s.P j)) :
    s.polygon j x = s.V j k + (s.P j*x-k) * (s.V j (k+1) - s.V j k) := by
  have hp := s.pos j
  rw [Set.mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp, mul_comm x] at hx
  rcases hx.2.eq_or_lt with h|h
  · have he : s.idx j x = k+1 := by
      unfold idx
      rw [h, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.floor_natCast]
    simp only [polygon, he, h, Nat.cast_add, Nat.cast_one]
    ring
  · have he : s.idx j x = k := (Nat.floor_eq_iff
      ((Nat.cast_nonneg k).trans hx.1)).mpr ⟨hx.1,h⟩
    simp only [polygon, he]

theorem polygon_error (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |s.F x - s.polygon j x| ≤ (2*s.cap j + 2) / s.P j := by
  have hp := s.pos j
  have hc := s.cap_nn j
  have aux : |s.approx j x - s.polygon j x| ≤ s.cap j / s.P j := by
    rcases hx.2.eq_or_lt with rfl|h
    · simp [polygon, approx, idx, P]
      exact div_nonneg hc hp.le
    have hk : s.idx j x < (grid s.b s.g j).size :=
      (Nat.floor_lt (mul_nonneg hp.le hx.1)).mpr (mul_lt_of_lt_one_right hp h)
    have h1 : |s.P j*x - s.idx j x| ≤ 1 := by
      rw [idx, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hp.le hx.1)))]
      linarith [Nat.lt_floor_add_one (s.P j*x)]
    simp only [approx, polygon, abs_sub_comm (s.V j (s.idx j x)), add_sub_cancel_left, abs_mul]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
      ((one_mul _).le.trans (s.adjacent j _ hk))
  exact (abs_sub_le _ (s.approx j x) _).trans
    ((add_le_add (s.close j hx) aux).trans_eq (by ring))

theorem uniform_polygon (hs : s.Slow) :
    TendstoUniformlyOn s.polygon s.F atTop (Set.Icc 0 1) := by
  have ht : Tendsto (fun j : ℕ => 4 * ((j:ℝ)^5 / 2^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 5
      (by norm_num : (1:ℝ) < 2)).const_mul 4
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hs, eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hε)] with j hb hj he
  intro x hx
  rw [Real.dist_eq]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  refine (s.polygon_error j hx).trans_lt (lt_of_le_of_lt ?_ he)
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    (by linarith [s.cap_le hb, one_le_pow₀ hj' (n := 5)]) (by positivity) (s.grows j)

#print axioms at_vertex
#print axioms on_cell
#print axioms uniform_polygon
end Smooth.Scheme
