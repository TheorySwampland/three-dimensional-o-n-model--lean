module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Reject
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

/-! A primary record admits one common even step with negligible first difference on each annulus. Transport to the small diagonal then rules out a nonzero local response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

theorem difference (b : Insertion.Base ν S hS p) (he : Dose.Budget.Eliminates ν)
    (s : Sequence ν) (hs : s.Bounds) (ht : Turn s) : s.Difference := by
  intro K _ δ hδ ε hε
  by_contra h
  let η := min δ 1 / 1024
  have hη : 0 < η := by unfold η; positivity
  have h₁ : 1024*η ≤ δ := by unfold η; linarith only [min_le_left δ 1]
  have h₂ : 8*η ≤ 1 := by unfold η; linarith only [min_le_right δ 1]
  have hf : ∃ᶠ i in atTop, Derivative.Failure s i K δ ε := not_eventually.mp h
  have hm (t : ℝ) (hp : 0 < t) : ∀ᶠ i in atTop, Derivative.Placement s i (K+1) t := by
    filter_upwards [s.placement b hs ht (K+1) (by omega) t (t^2) hp (sq_pos_of_pos hp)]
      with i hi x hx y hy z hz hxy hxz hyz
    exact hi x hx y hy z hz hxy hxz hyz 0
  obtain ⟨d,⟨w⟩⟩ := Derivative.sample hf h₁ h₂ hη hm
  obtain ⟨_,_,_,_,⟨u⟩⟩ := w.run b hs ht hη hε
  exact u.reject b he hs

theorem vanish (b : Insertion.Base ν S hS p) (he : Dose.Budget.Eliminates ν) : Result ν :=
  result_of b (diagonal b) (difference b he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
