module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Weight
import Mathlib.Tactic.Positivity

/-! Record a signed sequence in both weighted half-lines. The construction uses the same value at time zero and keeps the algebraic reading for every bounded input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Network Meet Resolve
open Word.Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {l : Filter ℕ} {w : ℕ → ℝ} {γ η C : ℝ}

set_option maxHeartbeats 1450000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1536

def encode (γ : ℝ) (f : ℤ → E) : Both E :=
  if h : ∃ C, Rated γ f C ∧ 0 < γ then
    let a := h.choose
    let r := h.choose_spec.1
    let b := h.choose_spec.2
    let u := fun i : ℤ => weight γ i • f i
    have hb (i : ℤ) : ‖u i‖ ≤ a := by
      rw [show u i = weight γ i • f i from rfl,norm_smul,
        Real.norm_of_nonneg (weight_pos b i).le]
      exact r i
    (Flow.Seq.of (fun i => u i) a fun i => hb i,
      Flow.Seq.of (fun i => u (-(i:ℤ))) a fun i => hb (-(i:ℤ)))
  else 0

theorem encode_read (hγ : 0 < γ) {f : ℤ → E} (h : Rated γ f C) (i : ℤ) :
    branch i (encode γ f) = weight γ i • f i := by
  rw [encode,dite_eq_left (show ∃ b, Rated γ f b ∧ 0 < γ from ⟨C,h,hγ⟩)]
  cases i with
  | ofNat n => rw [branch_nat]; rfl
  | negSucc n => rw [branch_neg]; rfl

theorem encode_matched (γ : ℝ) (f : ℤ → E) : matched (encode γ f) := by
  unfold encode
  split
  · change weight γ (-(0:ℤ)) • f (-(0:ℤ)) = weight γ 0 • f 0
    rw [neg_zero]
  · rfl

theorem encode_bound (hγ : 0 < γ) {f : ℤ → E} (h : Rated γ f C) :
    ‖encode γ f‖ ≤ C := by
  have hC := (mul_nonneg (weight_pos hγ 0).le (norm_nonneg _)).trans (h 0)
  rw [← sync_fixed (encode_matched γ f)]
  apply sync_bound _ hC
  intro n
  rw [encode_read hγ h,norm_smul,Real.norm_of_nonneg (weight_pos hγ n).le]
  exact h n

def sliceColumn (t : ℤ) : (D →L[ℝ] Both E) →L[ℝ] D →L[ℝ] E :=
  ContinuousLinearMap.compL ℝ D (Both E) E (branch t)

theorem sliceColumn_bound (t : ℤ) : ‖sliceColumn (D := D) (E := E) t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  exact ((branch t).opNorm_comp_le p).trans
    (mul_le_mul_of_nonneg_right (branch_norm t) (norm_nonneg p))

def stack : (D →L[ℝ] Both E) →L[ℝ] Both (D →L[ℝ] E) :=
  array sliceColumn zero_le_one sliceColumn_bound

theorem stack_read (p : D →L[ℝ] Both E) (x : D) (t : ℤ) :
    branch t (stack p) x = branch t (p x) := by
  rw [stack,array_read]
  rfl

theorem stack_bound : ‖stack (D := D) (E := E)‖ ≤ 1 :=
  array_bound (sliceColumn (D := D) (E := E)) zero_le_one sliceColumn_bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
