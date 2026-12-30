module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ends
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-! Families whose legs cluster at the two ends of one chain. Their cost
grows with the length of the chain at a rate independent of the number of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Volume
open QFTInfra.Foundation (Point radius)

variable {B ε r R : ℝ} {n L : ℕ} {v w : Family}

/-- The units near each end are bounded below as a fraction of that
end's scale. -/
def Span (B ε r R : ℝ) (w : Family) : Prop :=
  ∀ i, (w.2 i).last B ≤ R ∧
    ((radius (w.2 i).center ≤ r ∧ ε*r ≤ (w.2 i).first) ∨
     (radius (w.2 i).center ≤ R ∧ ε*R ≤ (w.2 i).first))

theorem Span.join (hv : Span B ε r R v) (hw : Span B ε r R w) : Span B ε r R (Flow.join v w) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using hv i
  | right i => simpa only [Flow.join,Fin.append_right] using hw i

theorem Span.ring (hB : 1 ≤ B) (hε : ε ≤ 1) (t : Critical.Spacing) (n : ℕ) :
    Span B ε t.val (4 * (t.val * B^n)) (Flow.ring (0,t) n) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    change t.val * B^n ≤ 4 * (t.val * B^(n+1)) ∧ _
    have h := t.property
    have hB' : 0 < B := zero_lt_one.trans_le hB
    refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ n)) h.le).trans
      (le_mul_of_one_le_left (mul_nonneg h.le (pow_nonneg hB'.le _)) (by norm_num)),
      Or.inl ⟨?_,mul_le_of_le_one_left h.le hε⟩⟩
    change radius (0 : Point 2) ≤ _
    simpa [radius] using h.le

theorem Span.breadth_le (hw : Span B ε r R w) (hr : 0 < r) (hrR : r ≤ R) :
    breadth B w.2 ≤ 2*R := by
  have hR := hr.trans_le hrR
  have hc (i) : radius ((w.2 i).center - 0) ≤ R := by
    rw [sub_zero]
    exact (hw i).2.elim (fun h => h.1.trans hrR) fun h => h.1
  refine Flow.breadth_le (by positivity)
    (fun i => (hw i).1.trans (le_mul_of_one_le_left hR.le one_le_two)) fun i j => ?_
  rw [two_mul]
  rw [← dist_center]
  refine (dist_triangle _ (center 0) _).trans ?_
  rw [dist_comm (center 0),dist_center,dist_center]
  exact add_le_add (hc i) (hc j)

/-- The part of the bound independent of the length of the chain. -/
def overhead (L : ℕ) (ε : ℝ) : ℝ :=
  1 + L + unitVolume * Real.log 8 +
    2 * (L * (unitVolume * (Real.log (ε⁻¹) + 3)))

private theorem Span.gap_bound (hB : 1 ≤ B) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 < r)
    (hw : Span B ε r (4 * (r * B^n)) w) (hl : w.1 ≤ L) :
    gaps w.2 (breadth B w.2) ≤ (overhead L ε - (1 + L)) + n * (5 * Real.log B) := by
  let R := 4 * (r * B^n)
  have hB' := zero_lt_one.trans_le hB
  have hR : r ≤ R := (le_mul_of_one_le_right hr.le (one_le_pow₀ hB)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hR₁ := le_mul_of_one_le_left (hr.trans_le hR).le one_le_two
  have hgap : gaps w.2 (breadth B w.2) ≤ unitVolume * Real.log (2 * R / r) +
      2 * (Fintype.card (Fin w.1) * (unitVolume * (Real.log (ε⁻¹) + 3))) := by
    refine (omega_mono (fun i => (w.2 i).first_pos) (hw.breadth_le hr hR)).trans ?_
    refine omega_two _ _ 0 hr hR hR₁ hε hε₁ fun i => ?_
    rw [sub_zero]
    exact (hw i).2
  have hv := unitVolume_pos
  have hv₁ : unitVolume ≤ 5 := by rw [unitVolume_eq]; linarith only [Real.pi_lt_d2]
  have hlog : Real.log (2 * R / r) = Real.log 8 + n * Real.log B := by
    rw [show 2 * R / r = 8 * B^n by unfold R; field_simp; ring,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h₁ := mul_le_mul_of_nonneg_right hv₁
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_nonneg hB))
  have h₂ : (w.1 : ℝ) ≤ L := by exact_mod_cast hl
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hv.le
    (add_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr hε₁)) (by norm_num : (0:ℝ) ≤ 3)))
  rw [hlog,Fintype.card_fin] at hgap
  unfold overhead
  linarith only [hgap,h₁,h₃]

theorem Span.expense_le (hB : 1 ≤ B) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 < r)
    (hw : Span B ε r (4 * (r * B^n)) w) (hl : w.1 ≤ L) (hm : count w.2 = n) :
    expense B w.2 ≤ overhead L ε + n * (1 + 5*Real.log B) := by
  have hp : 0 ≤ gaps w.2 (breadth B w.2) := Volume.nonneg _ _ _
  have hg := (mul_le_of_le_one_left hp (gapRate_le_one B)).trans (hw.gap_bound hB hε hε₁ hr hl)
  rw [expense,Fintype.card_fin,hm]
  linarith only [hg,show (w.1 : ℝ) ≤ L by exact_mod_cast hl]

/-- With the adjusted gap rate, each additional mark costs at most two. -/
theorem Span.expense_short (hB : 1 ≤ B) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 < r)
    (hw : Span B ε r (4 * (r * B^n)) w) (hl : w.1 ≤ L) (hm : count w.2 = n) :
    expense B w.2 ≤ overhead L ε + n * 2 := by
  have hu : 0 ≤ overhead L ε - (1 + L) := by
    unfold overhead
    have h₁ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε₁)
    have h₂ := Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)
    have h₃ := unitVolume_pos
    rw [add_assoc,add_sub_cancel_left]
    positivity
  have hg := gapRate_span B n hu (hw.gap_bound hB hε hε₁ hr hl)
  rw [expense,Fintype.card_fin,hm]
  linarith only [hg,show (w.1 : ℝ) ≤ L by exact_mod_cast hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
