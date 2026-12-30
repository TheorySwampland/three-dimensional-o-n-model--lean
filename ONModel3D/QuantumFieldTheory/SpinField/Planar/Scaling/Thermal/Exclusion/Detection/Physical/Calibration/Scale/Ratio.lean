module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Frame

/-! Precomposing a real frame with an order-preserving dilation
preserves its real coordinates and its positive representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity (Realizes)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Ratio (frame lift)
open Thermal.Exclusion.Delete.Exterior (Motion)
open Mixing (PositivePlane)

variable {P : Fiber} [CompleteSpace P.E] (G : Motion P) {b : ℝ} (hb : 0 < b)

include hb

theorem scaled_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Θ : Conjugation H} {j : P.E → H} (hj : Realizes Θ P j) :
    Realizes Θ P (fun x => j (G.L b x)) where
  add x y := by rw [map_add,hj.add]
  smul c x := by rw [map_smul,hj.smul]
  norm x := by rw [hj.norm,G.scale_norm hb]
  fixed x := hj.fixed _
  onto y hy := by
    obtain ⟨x,rfl⟩ := hj.onto y hy
    refine ⟨G.L b⁻¹ x,?_⟩
    rw [G.product b hb b⁻¹ (inv_pos.mpr hb),mul_inv_cancel₀ hb.ne',G.identity]

variable {U : Ultrafilter ℕ} {F : Frame P (U : Filter ℕ)}

theorem scaled_positive (hF : PositivePlane F)
    (hp : ∀ x ∈ P.positive, G.L b x ∈ P.positive) : PositivePlane (frame F G b) := by
  intro x hx
  obtain ⟨v,hv,he⟩ := hF _ (hp x hx)
  refine ⟨v,hv,?_⟩
  simpa only [lift F G hb] using he

theorem scaled_coordinates {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {W : Ultrafilter (ℕ × ℕ)} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {t : ℕ → ℝ} {ht : Tendsto t U atTop} {j : P.E → Hilbert hν (nested_le U hW) ht}
    (c : Coordinates (P := P) hν hW ht F j) :
    Coordinates (P := P) hν hW ht (frame F G b) (fun x => j (G.L b x)) where
  fixed _ := c.fixed _
  lift i x := (lift F G hb i x).trans (c.lift i _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale
end
