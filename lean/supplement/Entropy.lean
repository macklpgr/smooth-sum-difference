import Decoder

open Finset
noncomputable section
namespace Smooth

variable {ι C : Type} [Fintype ι] [Fintype C]

/-- Shannon entropy in nats of a function of a uniform finite input. -/
def entropy (f : ι → ℤ) : ℝ :=
  (∑ i, Real.log ((Fintype.card ι : ℝ) / #{j | f j = f i})) / Fintype.card ι

/-- Finite coding inequality. No independence of messages is required. -/
theorem coding (f : ι → ℤ) (e : ι → C) (r : C → ℤ) (he : ∀ i, r (e i) = f i)
    (w : C → ℝ) (hw : ∀ c, 0 < w c) (hs : ∑ c, w c ≤ 1) :
    entropy f ≤ (∑ i, -Real.log (w (e i))) / Fintype.card ι := by
  classical
  let N := (Fintype.card ι : ℝ)
  let a (c : C) := (#{i | e i = c} : ℝ)
  have cost : ∑ i, N * w (e i) / a (e i) ≤ N := by
    rw [← sum_fiberwise univ e]
    refine le_trans (b := ∑ c, N * w c) ?_ ?_
    · apply sum_le_sum
      intro c _
      have ha : 0 ≤ a c := by unfold a; positivity
      have hn : 0 ≤ N * w c := mul_nonneg (by unfold N; positivity) (hw c).le
      calc
        _ = ∑ _ ∈ univ.filter (fun i => e i = c), N * w c / a c := by
          exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ = a c * (N * w c / a c) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          rcases ha.eq_or_lt with h | h
          · rw [← h, zero_mul]; exact hn
          · rw [mul_div_cancel₀ _ h.ne']
    · rw [← mul_sum]
      exact mul_le_of_le_one_right (by unfold N; positivity) hs
  unfold entropy
  apply div_le_div_of_nonneg_right _ (by positivity)
  have key (i : ι) :
      Real.log (N / #{j | f j = f i}) ≤ -Real.log (w (e i)) + (N * w (e i) / a (e i) - 1) := by
    have ha : 0 < a (e i) := by
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨i, by simp⟩)
    have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    have hle : a (e i) ≤ (#{j | f j = f i} : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, by rw [← he j, ← he i, (mem_filter.mp hj).2]⟩
    refine (Real.log_le_log (div_pos hn (ha.trans_le hle))
      (div_le_div_of_nonneg_left hn.le ha hle)).trans ?_
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hn (hw (e i))) ha)
    rw [Real.log_div (mul_pos hn (hw _)).ne' ha.ne', Real.log_mul hn.ne' (hw _).ne'] at h
    rw [Real.log_div hn.ne' ha.ne']
    linarith
  refine (sum_le_sum (s := univ) (fun i _ => key i)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact add_le_of_nonpos_right (sub_nonpos.mpr cost)

variable {B : ℕ} {u : Fin B → Fin B} {t : ℤ}

def weight (m : Token u t) : ℝ :=
  match m with
  | .inl _ => 1 / (2 * (Fintype.card (alphabet u t) : ℝ))
  | .inr _ => 1 / (2 * (Fintype.card (Fin B × Option (slopes B : Type)) : ℝ))

theorem weight_pos (m : Token u t) : 0 < weight m := by
  cases m with
  | inl z =>
    have h := Fintype.card_pos_iff.mpr (show Nonempty (alphabet u t) from ⟨z⟩)
    unfold weight
    positivity
  | inr z =>
    have h := Fintype.card_pos_iff.mpr (show Nonempty (Fin B × Option (slopes B : Type)) from ⟨z⟩)
    unfold weight
    positivity

theorem token_sum (u : Fin B → Fin B) (t : ℤ) : ∑ m : Token u t, weight m ≤ 1 := by
  have h (n : ℕ) : (n : ℝ) * (1 / (2*n : ℝ)) ≤ 1/2 := by
    by_cases hz : n = 0
    · simp [hz]
    · have hp : (0 : ℝ) < n := by positivity
      field_simp
      exact le_rfl
  rw [Fintype.sum_sum_type]
  simp only [weight, sum_const, card_univ, nsmul_eq_mul]
  exact (add_le_add (h _) (h _)).trans (by norm_num)

variable {b : ℕ → ℕ} (g : ∀ j, Fin (b j) → Fin (b j)) (t : ℤ)

@[instance_reducible] def book : (j : ℕ) → Fintype (Transcript g t j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j+1 =>
    let _ := book j
    inferInstanceAs (Fintype (Transcript g t j × Token (g (j+1)) t))

def prob : (j : ℕ) → Transcript g t j → ℝ
  | 0, _ => 1
  | j+1, (p,m) => prob j p * weight m

theorem prob_pos (j : ℕ) : ∀ p, 0 < prob g t j p := by
  induction j with
  | zero => intro p; exact zero_lt_one
  | succ j ih => rintro ⟨p,m⟩; exact mul_pos (ih p) (weight_pos m)

theorem prob_sum (j : ℕ) : let _ := book g t j; ∑ p, prob g t j p ≤ 1 := by
  induction j with
  | zero => change ∑ _ : Unit, (1 : ℝ) ≤ 1; simp
  | succ j ih =>
    let _ := book g t j
    change ∑ p : Transcript g t j × Token (g (j+1)) t, prob g t j p.1 * weight p.2 ≤ 1
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ ih
    exact sum_le_sum fun p _ => by
      dsimp only
      rw [← mul_sum]
      exact mul_le_of_le_one_right (prob_pos g t j p).le (token_sum _ _)

/-- Actual cost along a path. Each step pays for the flag and the alphabet
selected by the parent slope, including optional slope data on high steps. -/
def bill : (j : ℕ) → (grid b g j).Cell → ℝ
  | 0, _ => 0
  | j+1, (x,_) =>
    let B := b (j+1)
    let n := if ((grid b g j).slope x).natAbs ≤ B then projected (g (j+1)) t
      else B * (2*(B^2+B)+2)
    bill j x + Real.log (2 * (n : ℝ))

theorem bill_eq (j : ℕ) : ∀ x p, valid g t j x p →
    -Real.log (prob g t j p) = bill g t j x := by
  induction j with
  | zero => intro x p _; simp [prob, bill]
  | succ j ih =>
    rintro ⟨x,i⟩ ⟨p,m⟩ ⟨hp,hm⟩
    rw [prob, Real.log_mul (prob_pos g t j p).ne' (weight_pos m).ne',
      neg_add, ih x p hp, bill]
    cases m with
    | inl z =>
      change ((grid b g j).slope x).natAbs ≤ b (j+1) at hm
      simp only [weight, ite_eq_left hm, (alphabet_sizes _ _).1, one_div, Real.log_inv, neg_neg]
    | inr z =>
      have h : b (j+1) < ((grid b g j).slope x).natAbs := hm.1
      simp only [weight, ite_eq_right h.not_ge, (alphabet_sizes (g (j+1)) t).2,
        one_div, Real.log_inv, neg_neg]

theorem endpoint_entropy (hb : Monotone b) (hB : ∀ j, 3 ≤ b (j+1)) (j : ℕ) :
    entropy ((grid b g j).project t) ≤
      (∑ x, bill g t j x) / ((grid b g j).size : ℝ) := by
  let _ := book g t j
  choose e he using decode_grid g t hb hB j
  refine (coding _ e (fun p => (decode g t j p).1) (fun x => (he x).2.1)
    _ (prob_pos g t j) (prob_sum g t j)).trans_eq ?_
  exact congrArg (fun z : ℝ => z / ((grid b g j).size : ℝ))
    (sum_congr rfl fun x _ => bill_eq g t j x _ (he x).1)

#print axioms endpoint_entropy

end Smooth
