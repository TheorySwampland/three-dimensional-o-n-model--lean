module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Quiet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Maximum

/-! The stress response has a divergence spectrum for every physical grid
realizing the law with the disk and ray laws and wedge kinematics. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete.Change (VaryRoot Uniform)
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves)
open Pair.Physical (value)
open Divergence.Field (exists_comparison flux_transfer)
open Equator.Peak.Wall (terminal tendsto_terminal)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {A α κ C γ c H b : ℝ}

/-- The divergence condition for a physical stress table. -/
theorem physical_diverges (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : 4 ≤ (k:ℝ)) (hA : 1 < A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b)
    (hM : Moves hν W Y k α κ A)
    (hR : ∀ j, ContinuousOn (value W Y k hk A j) (clusterLaws ν S p))
    (hQ : Q ∈ clusterLaws ν S p) :
    Diverges hν hS p (value W Y k hk A 0) Q := by
  obtain ⟨η,d,B,K⟩ := exists_comparison (W := W) (Y := Y) hν hk hg (zero_le_one.trans hA.le) hq hU hr
  intro t ht hl hn U hu V hV G hK hD hY
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he (i : ℕ) : ((spacing ∘ t) i).val = (Real.exp (t i))⁻¹ := Real.exp_neg (t i)
  obtain ⟨ρ,hρ,π,X,r⟩ := Recovery.Plane.exists_realization (a := spacing ∘ t) hS hl
  have h₀ := flux_transfer r hν hS ha hl hn hu hV ht he K hp
    (tendsto_terminal.comp ht) (Report.Mesh.terminal hν hS hp ht hl) hQ hg hA hq hU hr hR hM hK hD hY 0
  have heq : Equiv.swap (0 : Fin 3) 2 (Equiv.swap 1 2 (Fin.succ 0)) = 0 := by decide
  rw [heq] at h₀
  exact ⟨_,_,_,_,_,h₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
