import Slopes
import Transfer

open Finset
namespace Smooth

variable {B : ℕ}

def alphabet (g : Fin B → Fin B) (t : ℤ) :=
  univ.image fun i => ((g i).val : ℤ) + t * i.val

def slopes (B : ℕ) := Icc (-((B : ℤ)^2+B)) ((B : ℤ)^2+B)

/-- A low message is just a projected digit. A high message carries a digit
and, at the beginning of a run only, a bounded integer slope. -/
abbrev Token (g : Fin B → Fin B) (t : ℤ) :=
  (alphabet g t : Type) ⊕ (Fin B × Option (slopes B : Type))

theorem alphabet_sizes (g : Fin B → Fin B) (t : ℤ) :
    Fintype.card (alphabet g t) = projected g t ∧
    Fintype.card (Fin B × Option (slopes B : Type)) = B * (2*(B^2+B)+2) := by
  refine ⟨Fintype.card_coe _, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
    slopes, Int.card_Icc]
  congr 1
  rw [← Nat.cast_pow]
  omega

abbrev State := ℤ × Option ℤ

/-- State consists of the projected left endpoint in current mesh units and
an optional slope. The second component is cleared on every low message. -/
def readToken (j : ℕ) (g : Fin B → Fin B) (t : ℤ) (s : State) (m : Token g t) : State :=
  match m with
  | .inl z => (B * s.1 + z.val, none)
  | .inr (i,w) =>
    let v := (w.map Subtype.val).getD (s.2.getD 0)
    (B * s.1 + (offset j g v i.val + t * i.val), some (child j g v i))

/-- The tag is determined by the actual parent slope. A slope field occurs
precisely when entering a high run. -/
def allowed {g : Fin B → Fin B} {t : ℤ} (v : ℤ) (s : State) (m : Token g t) : Prop :=
  match m with
  | .inl _ => v.natAbs ≤ B
  | .inr (_,w) => B < v.natAbs ∧ (w = none ↔ s.2 ≠ none)

def tracks (B : ℕ) (v : ℤ) (o : Option ℤ) : Prop :=
  match o with
  | none => v.natAbs ≤ B^2+B
  | some w => w = v

theorem low_active (j : ℕ) (hB : 3 ≤ B) (v : ℤ) (h : v.natAbs ≤ B) :
    active (j+1) B v := by
  have he : B < B^2 := by nlinarith
  exact lt_of_lt_of_le (h.trans_lt he)
    ((Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 2 ≤ 3)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)))

theorem send (j : ℕ) (g : Fin B → Fin B) (t v : ℤ) (s : State)
    (hB : 3 ≤ B) (hs : tracks B v s.2) (i : Fin B) :
    ∃ m : Token g t, allowed v s m ∧
      (readToken (j+1) g t s m).1 = B * s.1 + (offset (j+1) g v i.val + t * i.val) ∧
      tracks B (child (j+1) g v i) (readToken (j+1) g t s m).2 := by
  by_cases h : v.natAbs ≤ B
  · have ha := low_active j hB v h
    let z : alphabet g t := ⟨((g i).val : ℤ) + t * i.val,
      mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
    refine ⟨.inl z, h, ?_, ?_⟩
    · simp [readToken, z, offset, ha, i.isLt]
    · change (child (j+1) g v i).natAbs ≤ B^2+B
      have hh := local_bound g ha i
      have := Nat.mul_le_mul_left B h
      rw [sq]
      split at hh <;> omega
  · have hv := lt_of_not_ge h
    rcases s with ⟨p, _ | w⟩
    · change v.natAbs ≤ B^2+B at hs
      have hm : v ∈ slopes B := by
        apply mem_Icc.mpr
        apply abs_le.mp
        have := Int.ofNat_le.mpr hs
        simpa using this
      refine ⟨.inr (i, some ⟨v, hm⟩), ⟨hv, by simp⟩, rfl, rfl⟩
    · change w = v at hs
      subst w
      exact ⟨.inr (i, none), ⟨hv, by simp⟩, rfl, rfl⟩

variable {b : ℕ → ℕ} (g : ∀ j, Fin (b j) → Fin (b j)) (t : ℤ)

/-- A transcript has one message at each refinement. -/
def Transcript : ℕ → Type
  | 0 => Unit
  | j+1 => Transcript j × Token (g (j+1)) t

def decode : (j : ℕ) → Transcript g t j → State
  | 0, _ => (0, none)
  | j+1, (p,m) => readToken (j+1) (g (j+1)) t (decode j p) m

def valid : (j : ℕ) → (grid b g j).Cell → Transcript g t j → Prop
  | 0, _, _ => True
  | j+1, (x,_), (p,m) =>
    valid j x p ∧ allowed ((grid b g j).slope x) (decode g t j p) m

def Grid.project (S : Grid) (t : ℤ) (x : S.Cell) : ℤ := S.left x + t * S.index x

/-- The decoder only receives the transcript, the public digit maps, and
the slope of the projection. Every cell admits a correctly flagged transcript. -/
theorem decode_grid (hb : Monotone b) (hB : ∀ j, 3 ≤ b (j+1)) (j : ℕ) :
    ∀ x : (grid b g j).Cell, ∃ p : Transcript g t j,
      valid g t j x p ∧ (decode g t j p).1 = (grid b g j).project t x ∧
      tracks (b j) ((grid b g j).slope x) (decode g t j p).2 := by
  induction j with
  | zero =>
    intro x
    refine ⟨(), trivial, ?_, ?_⟩
    · simp [decode, grid, Grid.project, Grid.start]
    · change (0 : ℤ).natAbs ≤ b 0 ^ 2 + b 0
      simp
  | succ j ih =>
    rintro ⟨x,i⟩
    obtain ⟨p, hp, he, hs⟩ := ih x
    have hs' : tracks (b (j+1)) ((grid b g j).slope x) (decode g t j p).2 := by
      cases h : (decode g t j p).2 <;> rw [h] at hs
      · exact le_trans hs (Nat.add_le_add (Nat.pow_le_pow_left (hb (Nat.le_succ j)) 2)
          (hb (Nat.le_succ j)))
      · exact hs
    obtain ⟨m, hm, hv, hw⟩ := send j (g (j+1)) t _ _ (hB j) hs' i
    refine ⟨(p,m), ⟨hp, hm⟩, ?_, hw⟩
    rw [decode, hv, he]
    simp only [grid, Grid.project, Grid.refineGrid, Nat.cast_add, Nat.cast_mul]
    ring

#print axioms alphabet_sizes
#print axioms decode_grid

end Smooth
