module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Physical

/-! Restriction to a magnetic sector known to be stable under rotations.
Only a finite-dimensional slice is projected, so the ambient sector
itself need not be closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open Critical
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
local notation "K" => Stress.magneticExtension (normalizedKernel Q)
local notation "angles₀" => angles s.geometry.conformal s.geometry.bounded
variable {d : ℝ} {W : Submodule ℝ (Space (Stress.magneticExtension (normalizedKernel Q)) Δ)}
local notation "A" => angles₀ d

def Rotations (W : Submodule ℝ (Space K Δ)) : Prop :=
  ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ v ∈ W, spatial K Δ B v ∈ W

def slice (W : Submodule ℝ (Space K Δ)) (d : ℝ) : Submodule ℝ (Primary K Δ d) :=
  W.comap (Primary K Δ d).subtype

theorem stable (h : Rotations W) (d : ℝ) : Stable (angles₀ d) (slice W d) := by
  let := finite s d
  intro v hv
  have he (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
      motion s.geometry.conformal s.geometry.bounded d hij t v ∈ slice W d :=
    h _ (plane_orthogonal hij (-t)) v.val hv
  exact ⟨derivative _ (turnX s.geometry.conformal s.geometry.bounded d)
      (he 0 1 (by decide)),
    derivative _ (turnY s.geometry.conformal s.geometry.bounded d) (he 0 2 (by decide)),
    derivative _ (turnZ s.geometry.conformal s.geometry.bounded d) (he 1 2 (by decide))⟩

theorem span_inside (h : Rotations W) (d : ℝ) :
    Submodule.span ℝ {v : Primary K Δ d | v.val ∈ W ∧ ∃ m : ℕ,
      (angles₀ d).C v = ((m:ℝ)*(m+1)) • v} = slice W d := by
  let := finite s d
  let : CompleteSpace (slice W d) := FiniteDimensional.completeSpace ℝ _
  exact project_span _ _ (preserves_C _ _ (stable s h d)) (span s d)

variable {m : ℕ} {v : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ d}

theorem insideX (h : Rotations W) (hw : v.val ∈ W)
    (hv : (A).C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → Primary K Δ d, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-(A).X (G t)) t ∧ HasDerivAt G ((A).X (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      (A).C (F t) = ((m:ℝ)*(m+1)) • F t ∧ (A).C (G t) = ((m:ℝ)*(m+1)) • G t ∧
      (F t).val ∈ W ∧ (G t).val ∈ W := by
  let := finite s d
  exact internal A (slice W d) (stable s h d) hw hv

theorem insideY (h : Rotations W) (hw : v.val ∈ W)
    (hv : (A).C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → Primary K Δ d, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-(A).Y (G t)) t ∧ HasDerivAt G ((A).Y (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      (A).C (F t) = ((m:ℝ)*(m+1)) • F t ∧ (A).C (G t) = ((m:ℝ)*(m+1)) • G t ∧
      (F t).val ∈ W ∧ (G t).val ∈ W := by
  let := finite s d
  exact internal_cycle A (slice W d) (stable s h d) hw hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
