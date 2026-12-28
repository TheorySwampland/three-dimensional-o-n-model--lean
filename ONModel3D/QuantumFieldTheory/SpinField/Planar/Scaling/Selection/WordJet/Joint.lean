module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Join the sparse row calculation to the finite word comparison.
All costs depending on the depth of a raw mark are absorbed before
choosing the degree of the formal expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

open Filter Finset PowerSeries Asymptotics Real
open Meet.Sparse

variable {ι : Type*} {l : Filter ι} {a F : ι → ℝ} {H : ι → History}
    {z : ∀ s, Thread.Path (H s)} {v : ι → Change} {k B D : ℕ} {L U c : ℝ}

private theorem pay_mark {n : ℕ} {a F : ℝ} {b A : ℕ} (ha : 0 < a) (hf : 0 ≤ F)
    (hn : ((n:ℝ)+1)*a ≤ 1) (hc : (1+F)*a^b ≤ 1) :
    (1 + (n:ℝ) * (3*F)) * a^(A+b+1) ≤ 3*a^A := by
  have ht : 1 + (n:ℝ) * (3*F) ≤ 3*(n+1:ℝ)*(1+F) := by
    linarith only [hf, Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_right ht (pow_nonneg ha.le _)).trans ?_
  calc
    _ = ((n+1:ℝ)*a) * ((1+F)*a^b) * (3*a^A) := by rw [pow_succ, pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((mul_le_mul hn hc (by positivity) zero_le_one).trans_eq (one_mul _))

/-- Inputs at one fixed depth multiplier. The source and target legs
are observed on a common sparse history. Only individual leg moments
are assumed above degree zero. -/
structure Joint (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (z : ∀ s, Thread.Path (H s)) (v : ι → Change) (k B D : ℕ)
    (L U c : ℝ) (F : ι → ℝ) : Prop where
  reports : Thread.Reports l a H z k B
  mass : ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1
  real : ∀ A : ℕ, ∀ᶠ s in l,
    (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ A) (a s ^ A) (√(a s))
  length : ∀ᶠ s in l, ((v s).legs.card : ℝ) ≤ L * Meet.window a s
  one : 1 ≤ U
  second : ∀ᶠ s in l, (v s).Second k (a s) U
  single : ∀ m d, ∀ᶠ s in l, (v s).Single k m d (a s) (√(a s))⁻¹ (√(a s))⁻¹
  growth : 0 ≤ c
  mark : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (c * Meet.depth a D s)
  reading : ∀ᶠ s in l, Reading (z s) (v s) (F s)

theorem Joint.window (h : Joint l a H z v k B D L U c F) (ha : Meet.PositiveScale l a) :
    Window l a v k L U := by
  have hm := single_moments ha h.length h.single
  refine ⟨h.one, h.length, h.second, fun m d => (hm m d).mono fun _ hs => hs.1,
    fun d => (hm 0 d).mono fun _ hs => hs.2, ?_⟩
  intro A
  have hl : ∀ᶠ s in l, ((v s).legs.card + 1 : ℝ) * a s ≤ 1 := by
    filter_upwards [log_cost (t := fun s => (v s).origin) ha h.length zero_le_one 1,
      ha.pos, ha.zero.eventually_le_const zero_lt_one] with s hs hp hu
    rw [mul_one, pow_one] at hs
    have h₁ := sqrt_pos.mpr hp
    have h₂ : √(a s) ≤ 1 := by simpa using sqrt_le_sqrt hu
    have h₃ : (√(a s))⁻¹ ≤ (a s)⁻¹ := by
      simpa only [inv_pow, sq_sqrt hp.le] using
        le_self_pow₀ ((one_le_inv₀ h₁).mpr h₂) (by decide : (2:ℕ) ≠ 0)
    exact (mul_le_mul_of_nonneg_right (hs.trans h₃) hp.le).trans_eq (inv_mul_cancel₀ hp.ne')
  obtain ⟨b, hb⟩ := mark_cost ha h.growth (h.mark.mono fun _ hs => hs.2)
  filter_upwards [h.reports.terminal ha h.mass h.real (A+b+1)] with m ht
  apply IsBigO.of_bound 3
  filter_upwards [ha.pos, hl, h.mark, hb, h.reading, ht] with s hs hn hf hc hr he
  have hpos : 0 ≤ (v s).variation k m (a s) := sum_nonneg ((v s).error_nonneg _ _ _)
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (pow_nonneg hs.le _)]
  have hf' := hf.1
  exact (hr.bound k m (a s)).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans (pay_mark hs hf' hn hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change
