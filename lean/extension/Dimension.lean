import BinBridge
import BillEstimate

open Filter Finset Topology
noncomputable section
namespace Smooth

/-- Maximum normalized dyadic entropy at precision n. -/
def rate (T : Finset ℤ) (hT : T.Nonempty) (F : ℝ → ℝ) (n : ℕ) :=
  T.sup' hT fun t => shannon (bin F t n) / ((n:ℝ) * Real.log 2)

def upper (T : Finset ℤ) (hT : T.Nonempty) (F : ℝ → ℝ) :=
  limsup (rate T hT F) atTop

theorem rate_nonneg (T : Finset ℤ) (hT : T.Nonempty) (F : ℝ → ℝ) (n : ℕ) :
    0 ≤ rate T hT F n := by
  obtain ⟨t,ht⟩ := hT
  refine le_trans ?_ (le_sup' (s := T)
    (fun t => shannon (bin F t n) / ((n:ℝ) * Real.log 2)) ht)
  refine div_nonneg (tsum_nonneg ?_) (by positivity)
  intro z
  have hm := mass_bounds (bin F t n) z
  exact mul_nonneg hm.1 (neg_nonneg.mpr (Real.log_nonpos hm.1 hm.2))

theorem overhead (A B ε : ℝ) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A + B * Real.log n ≤ ε * n := by
  have hp : 0 < ε / 2 / B := by positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hp),
    ht.eventually (eventually_ge_atTop (A / (ε/2)))] with n hn ha
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  have hx := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) hB.le
  rw [← mul_assoc, mul_div_cancel₀ _ hB.ne'] at hx
  have hy := (div_le_iff₀ (half_pos he)).mp ha
  linarith

namespace Scheme
variable (s : Scheme)

theorem narrow (j n : ℕ) (hj : s.b j ≤ j) (hn : j ≤ n) (h1 : 1 ≤ n)
    (t : ℤ) (ht : t.natAbs ≤ n) :
    Real.log (s.width t j) ≤ Real.log 13 + 5 * Real.log n := by
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hn' : (0:ℝ) < n := by linarith
  have h5 : (n:ℝ) ≤ (n:ℝ)^5 := le_self_pow₀ h1' (by decide)
  have hc := (s.cap_le hj).trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn) 5)
  have ht' : |(t:ℝ)| ≤ n := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast ht
  have hw : s.width t j ≤ 13 * (n:ℝ)^5 := by
    rw [width, radius_eq]
    linarith
  refine (Real.log_le_log (by unfold width; positivity) hw).trans_eq ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num

theorem all_scales (hs : s.Slow) (t : ℤ) (q r : ℝ) (hp : 0 < q)
    (hq : s.Cheap t q) (hr : q < r) :
    ∀ᶠ n : ℕ in atTop, shannon (bin s.F t n) / ((n:ℝ)*Real.log 2) ≤ r := by
  obtain ⟨C,hC⟩ := s.total_bill t q hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and hC)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop t.natAbs,
    hpow.eventually (eventually_gt_atTop (s.P N)),
    overhead (C + Real.log 13 + 1) (q+5) ((r-q)*Real.log 2) (by linarith)
      (mul_pos (sub_pos.mpr hr) h2)] with n hn ht hbig ho
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hu : 1 < (2:ℝ)^n := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨j,hj,hj'⟩ := s.crossing _ hu
  have hjn : j+1 ≤ n := by
    by_contra! h
    exact hj.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show n ≤ j by omega)).trans (s.grows _))
  have hNj : N ≤ j+1 := by
    by_contra! h
    exact hbig.not_ge (hj'.trans (s.increasing h.le))
  obtain ⟨hb,hbill⟩ := hN _ hNj
  have lp : Real.log (s.P (j+1)) ≤ (n:ℝ) * Real.log 2 + Real.log n := by
    have hb' : (0:ℝ) < s.b (j+1) := by linarith [s.three (j+1)]
    rw [step, Real.log_mul (s.pos _).ne' hb'.ne', ← Real.log_pow]
    exact add_le_add (Real.log_le_log (s.pos _) hj.le)
      (Real.log_le_log hb' (Nat.cast_le.mpr (hb.trans hjn)))
  rw [div_le_iff₀ (by positivity)]
  have hbnd := s.entropy_bound hs t n (j+1) hj'
  unfold meanBill at hbnd
  linarith only [hbnd, hbill, mul_le_mul_of_nonneg_left lp hp.le, ho, s.narrow _ _ hb hjn hn t ht]

#print axioms all_scales
end Scheme

def Controlled (T : Finset ℤ) (hT : T.Nonempty) (F : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ r > a, ∀ᶠ n in atTop, rate T hT F n ≤ r

theorem Controlled.upper_le {T : Finset ℤ} {hT : T.Nonempty} {F : ℝ → ℝ} {a : ℝ}
    (h : Controlled T hT F a) : upper T hT F ≤ a := by
  apply le_of_forall_gt
  intro r hr
  obtain ⟨q,hq,hqr⟩ := exists_between hr
  exact lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ)
    (Eventually.of_forall (rate_nonneg T hT F))) (h q hq)) hqr

theorem upper_bound (T : Finset ℤ) (hT : T.Nonempty) (s : Scheme) (hs : s.Slow)
    (a : ℝ) (ha : d T ≤ a)
    (hc : ∀ q > a, ∀ t ∈ T, s.Cheap t q) :
    Controlled T hT s.F a := by
  intro r hr
  obtain ⟨q,hq,hqr⟩ := exists_between hr
  obtain ⟨_,_,_,hp,_⟩ := near T hT q (ha.trans_lt hq)
  simp only [rate, sup'_le_iff, eventually_all_finset]
  exact fun t ht => s.all_scales hs t q r hp (hc q hq t ht) hqr

#print axioms upper_bound
end Smooth
