module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Growth
import Mathlib.Tactic.Positivity

/-! Single-ring moment criteria for the two actual bases. All joint
second-moment tests are on zero-degree subwords. The two marginal
moment estimates never involve an entire positive-degree word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Filter Finset PowerSeries Real

theorem Subword.extend {Ω I : Type*} {s : Finset Ω} {p : Ω → ℝ} {u : Finset I}
    {z : Ω → I → ℝ} {w : Ω → Option I → ℝ} {C : ℝ}
    (h : Subword s p u z C) (hc : 1 ≤ C)
    (he : ∀ x ∈ s, ∀ i, w x i = Option.elim' 1 (z x) i) :
    Subword s p u.insertNone w C := by
  intro v hv
  have hsub : v.eraseNone ⊆ u := fun _ hi => some_mem_insertNone.mp (hv (mem_eraseNone.mp hi))
  have h₁ := h _ hsub
  simp only [prod_eraseNone] at h₁
  refine le_trans ?_ (h₁.trans (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hc) _)
    (pow_le_pow_right₀ hc (card_eraseNone_le v)) _))
  exact le_of_eq (sum_congr rfl fun x hx => by simp only [he x hx])

namespace Change

variable {t : Change} {B : ℝ}

/-- In a genuine homogeneous shift the original constant term is
independent of the test direction. -/
theorem second_of_zero (hc : 1 ≤ B)
    (hz : ∀ x ∈ t.atoms, ∀ i, coeff 0 (t.pair x i).f = C (coeff 0 (coeff 0 (t.pair x i).f)))
    (hq : Subword t.atoms t.q t.legs (fun x i => |coeff 0 (coeff 0 (t.pair x i).f)|) B)
    (hp : Subword t.atoms t.p t.legs (fun x i => |coeff 0 (t.pair x i).F|) B)
    (k : ℕ) (a : ℝ) : t.Second k a B := by
  refine ⟨hc, hq.extend hc ?_, hp.extend hc ?_⟩
  · intro x hx i
    cases i with
    | none => exact (congrArg (testNorm k a) (t.q_unit x hx)).trans (test_one k a)
    | some i =>
      change testNorm k a (coeff 0 (t.pair x i).f) = _
      rw [hz x hx i, testNorm, radius_C, realNorm_eq]
      rfl
  · intro x hx i
    cases i with
    | none =>
      change realNorm (coeff 0 (t.P x)) = (1:ℝ)
      rw [t.p_unit x hx, realNorm_eq, abs_one]
    | some i => exact realNorm_eq _

def originalSlot (t : Change) (k m : ℕ) (a r : ℝ) (x : t.Ω) (i : Option t.I) : ℝ :=
  i.elim (1 + 16 * radius (testNorm k a) m (r^2) (t.Q x))
    fun j => (t.pair x j).original k m a r

def shiftedSlot (t : Change) (k : ℕ) (x : t.Ω) (i : Option t.I) : ℝ :=
  i.elim (1 + testNorm k 1 (t.P x)) fun j => (t.pair x j).shifted k

def Single (t : Change) (k m d : ℕ) (a r K : ℝ) : Prop :=
  ∀ i ∈ t.legs.insertNone,
    (∑ x ∈ t.atoms, t.q x * (t.originalSlot k m a r x i)^d ≤ K) ∧
    (∑ x ∈ t.atoms, t.p x * (t.shiftedSlot k x i)^d ≤ K)

theorem Single.moments {k m d : ℕ} {a r K : ℝ} (h : t.Single k m d a r K) :
    t.momentQ k m a r d ≤ (t.legs.card+1:ℝ)^(d+1) * K ∧
    t.momentP k d ≤ (t.legs.card+1:ℝ)^(d+1) * K := by
  have ho (x : t.Ω) (_ : x ∈ t.atoms) (i) (_ : i ∈ t.legs.insertNone) :
      0 ≤ t.originalSlot k m a r x i := by
    cases i with
    | none => exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (apply_nonneg _ _))
    | some _ => exact Pair.original_nonneg _ _ _ _ _
  have ht (x : t.Ω) (_ : x ∈ t.atoms) (i) (_ : i ∈ t.legs.insertNone) :
      0 ≤ t.shiftedSlot k x i := by
    cases i with
    | none => exact add_nonneg zero_le_one (apply_nonneg _ _)
    | some _ => exact Pair.shifted_nonneg _ _
  have hq := sum_moment t.hq insertNone_nonempty (t.originalSlot k m a r) ho
    (fun i hi => (h i hi).1)
  have hp := sum_moment t.hp insertNone_nonempty (t.shiftedSlot k) ht (fun i hi => (h i hi).2)
  simp only [sum_insertNone, card_insertNone, Nat.cast_add, Nat.cast_one] at hq hp
  exact ⟨hq, hp⟩

variable {ι : Type*} {l : Filter ι} {v : ι → Change} {a : ι → ℝ} {k : ℕ}

theorem single_moments (ha : Meet.PositiveScale l a)
    (hl : ∀ᶠ s in l, ((v s).legs.card : ℝ) ≤ B * Meet.window a s)
    (h : ∀ m d, ∀ᶠ s in l,
      (v s).Single k m d (a s) (√(a s))⁻¹ (√(a s))⁻¹) (m d : ℕ) :
    ∀ᶠ s in l, (v s).momentQ k m (a s) (√(a s))⁻¹ d * a s ≤ 1 ∧
      (v s).momentP k d * a s ≤ 1 := by
  have hc := log_cost (t := fun s => (v s).origin) ha hl zero_le_one (d+1)
  filter_upwards [h m d, ha.pos, hc] with s hs hp hb
  rw [mul_one] at hb
  have hi := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (sqrt_nonneg (a s)))
  rw [← sq, inv_pow, sq_sqrt hp.le] at hi
  obtain ⟨h₁, h₂⟩ := hs.moments
  exact ⟨(mul_le_mul_of_nonneg_right (h₁.trans hi) hp.le).trans_eq (inv_mul_cancel₀ hp.ne'),
    (mul_le_mul_of_nonneg_right (h₂.trans hi) hp.le).trans_eq (inv_mul_cancel₀ hp.ne')⟩

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
