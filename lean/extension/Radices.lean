import BillEstimate
import Regularity
import Mathlib.Data.Nat.Find

open Filter Finset Topology
noncomputable section
namespace Smooth

def slack (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

theorem slack_pos (k) : 0 < slack k := by unfold slack; positivity

theorem slack_anti : Antitone slack := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1) (by exact add_le_add (Nat.cast_le.mpr h) le_rfl)

theorem small_slack {d q : ℝ} (h : d < q) : ∃ k, d + 3*slack k < q := by
  have ht : Tendsto (fun k => d + 3*slack k) atTop (𝓝 d) := by
    simpa [slack] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3).const_add d
  exact (ht.eventually (gt_mem_nhds h)).exists

/-- At precision k the radix pays both the flag and a reserve for large slopes. -/
def Good (T : Finset ℤ) (k B : ℕ) : Prop :=
  3 ≤ B ∧ 12 ≤ slack k * B ∧
  ∃ g : Fin B → Fin B, (∀ i, i.val = 0 → (g i).val = 0) ∧
    ∀ t ∈ T, Real.log (2 * (projected g t : ℝ)) ≤ (d T + 2*slack k) * Real.log B

theorem good_down {T : Finset ℤ} {i j B : ℕ} (h : i ≤ j) (hg : Good T j B) :
    Good T i B := by
  obtain ⟨hb,hd,g,hg,ht⟩ := hg
  have hn : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  refine ⟨hb, hd.trans (mul_le_mul_of_nonneg_right (slack_anti h) (by positivity)),
    g,hg, fun t hm => (ht t hm).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [slack_anti h]) hn

theorem good_exists (T : Finset ℤ) (hT : T.Nonempty) (k : ℕ) : ∃ B, Good T k B := by
  have hp := slack_pos k
  obtain ⟨N,hN⟩ := exists_nat_gt (12 / slack k)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (Real.log 2 / slack k)))
  obtain ⟨B,nz,g,hb,hg,ht⟩ := digits T hT _ hp (N+M+3)
  have hB : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have h12 : 12 ≤ slack k * B := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
  have h2 : Real.log 2 ≤ slack k * Real.log B := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (hM B (by omega))
  refine ⟨B, by omega, h12, g, ?_, fun t hm => ?_⟩
  · intro i hi
    rw [show i = 0 from Fin.ext hi, hg]
    rfl
  · have he : 0 < projected g t := by
      unfold projected vals
      exact card_pos.mpr (image_nonempty.mpr ⟨0, mem_univ _⟩)
    have hh : (0:ℝ) < projected g t := by exact_mod_cast he
    have hu := Real.log_le_log hh (ht t hm)
    rw [Real.log_rpow hB] at hu
    rw [Real.log_mul (by norm_num) hh.ne']
    linarith

theorem family (T : Finset ℤ) (hT : T.Nonempty) :
    ∃ B : ℕ → ℕ, Monotone B ∧ ∀ k, Good T k (B k) := by
  classical
  let B (k : ℕ) := Nat.find (good_exists T hT k)
  have h (k) : Good T k (B k) := Nat.find_spec (good_exists T hT k)
  exact ⟨B, fun i j hij => Nat.find_min' (good_exists T hT i) (good_down hij (h j)), h⟩

theorem schedule (B : ℕ → ℕ) (L : ℝ → ℝ) (hm : MonotoneOn L (Set.Ici 1))
    (hl : Tendsto L atTop atTop) :
    ∃ τ : ℕ → ℕ, Monotone τ ∧ Tendsto τ atTop atTop ∧
      (∀ᶠ j in atTop, B (τ j) ≤ j) ∧
      ∀ᶠ j in atTop, (B (τ (j+1)) : ℝ)^4 ≤ L (2^j) := by
  classical
  let p (j k : ℕ) := B k ≤ j ∧ (B k : ℝ)^4 ≤ L (2^(j-1))
  let τ (j : ℕ) := Nat.findGreatest (p j) j
  have ev (k : ℕ) : ∀ᶠ j in atTop, k ≤ j ∧ p j k := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hl.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2))).eventually (eventually_ge_atTop ((B k : ℝ)^4)))
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (B k),
      eventually_ge_atTop (N+1)] with j hj hb hn
    exact ⟨hj,hb,hN (j-1) (by omega)⟩
  have valid : ∀ᶠ j in atTop, p j (τ j) := (ev 0).mono fun _ h => Nat.findGreatest_spec h.1 h.2
  refine ⟨τ, ?_, tendsto_atTop.2 (fun k => (ev k).mono fun _ h =>
    Nat.le_findGreatest h.1 h.2), valid.mono (fun _ h => h.1), ?_⟩
  · intro i j hij
    refine Nat.findGreatest_mono (fun k h => ⟨h.1.trans hij, h.2.trans ?_⟩) hij
    have h2 : (1:ℝ) ≤ 2 := by norm_num
    exact hm (one_le_pow₀ h2) (one_le_pow₀ h2)
      (pow_le_pow_right₀ h2 (Nat.sub_le_sub_right hij _))
  · obtain ⟨N,hN⟩ := eventually_atTop.1 valid
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (hN (j+1) (by omega)).2

theorem assemble (T : Finset ℤ) (B τ : ℕ → ℕ) (hm : Monotone B)
    (hg : ∀ k, Good T k (B k)) (hτ : Monotone τ) :
    ∃ s : Scheme, s.b = B ∘ τ ∧ ∀ (q : ℝ) (k : ℕ), d T + 3 * slack k ≤ q →
      (∀ᶠ j in atTop, k ≤ τ j) → ∀ t ∈ T, s.Cheap t q := by
  choose g hz ht using fun j => (hg (τ j)).2.2
  let s : Scheme := ⟨B ∘ τ, fun j => (hg (τ j)).1, hm.comp hτ, g, fun j => hz j _ rfl⟩
  refine ⟨s, rfl, fun q k hk he t hu => ⟨slack k, slack_pos k, ?_⟩⟩
  filter_upwards [he] with j hj
  have hj' := hj.trans (hτ (Nat.le_succ j))
  have hn : 0 ≤ Real.log (B (τ (j+1))) :=
    Real.log_nonneg (by linarith [show (3:ℝ) ≤ B (τ (j+1)) by exact_mod_cast (hg _).1])
  exact ⟨(good_down hj (hg _)).2.1, (ht (j+1) t hu).trans
    (mul_le_mul_of_nonneg_right (by linarith [slack_anti hj']) hn)⟩

#print axioms schedule
#print axioms assemble
end Smooth
