module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Window

/-! At the initial scale, the calibration coordinate is exactly
the translated magnetic sum with the odd-width volume unit.
The sine law then gives both color covariance and the true mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory StatisticalMechanics PhaseDiagram Critical Scaling
open Layer.Match
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Bump (mesh translate)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype A]
    {S : LatticeFamily} {ψ : RealTest} {L : ℕ} {e : Gain} {t : ℝ}
    {P : Sensor (A × Bits) 0 L}

def Calibrated (P : Sensor (A × Bits) 0 L) (e : Gain) (t : ℝ) (w : Site → ℝ) : Prop :=
  ∀ σ i, marginal (P.read σ i) =
    e.law t (fun j => magnetic (box L) w j (shift (center 0 L i) σ))

theorem calibrated (ν : ProbabilityMeasure Ω) (hS : IsRawField S)
    (hψ : Stair.Interior ψ) (f : I → RealTest) (R : Vector I → Law A)
    (hp : ∀ σ i, P.read σ i = channel e R t (fun k => Bump.scale ν L *
      S (mesh L) σ (translate i (componentTest (N := 2) k.2 (tests ψ f k.1))))) :
    Calibrated P e t (Stair.window ν L ψ) := by
  intro σ i
  rw [hp,channel,marginal_response]
  exact congrArg (e.law t) (funext fun j => (Stair.field_raw ν hS hψ L i j σ).symm)

variable {w : Site → ℝ}

private theorem shift_origin (σ : Ω) : shift 0 σ = σ := by
  funext x
  rw [shift,zero_add]

theorem Calibrated.average (h : Calibrated P e t w) (j : Fin 2) (σ : Ω) :
    Tag.average P j σ = e.val * Real.sin (t * magnetic (box L) w j σ) := by
  rw [Tag.average,marginal_mean,h,Gain.mean]
  simp only [center,smul_zero,zero_add,shift_origin]

theorem Calibrated.aligned (h : Calibrated P e t w) : Aligned L P.read where
  continuous i b := by
    simp_rw [h _ _]
    exact (e.continuous t b).comp (continuous_pi fun j =>
      ((VectorTest.magnetic _ _).continuous j).comp (continuous_shift _))
  translated σ i := by
    rw [h,h]
    simp only [center,smul_zero,zero_add,shift_origin]
  rotated g U hg σ i := by
    rw [h,h]
    let τ := shift (center 0 L i) σ
    have he : (fun j => magnetic (box L) w j (shift (center 0 L i) (rotateConfig U σ))) =
        g.act (fun j => magnetic (box L) w j τ) := by
      funext j
      change field (box L) w (rotateConfig U τ) j = _
      rw [covariant_field _ _ U τ]
      exact hg _ _
    rw [he]
    exact g.carries_law _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
