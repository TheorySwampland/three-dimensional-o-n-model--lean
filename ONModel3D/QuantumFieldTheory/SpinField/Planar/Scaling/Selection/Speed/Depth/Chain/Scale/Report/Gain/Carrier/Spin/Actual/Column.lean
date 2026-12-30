module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Record
import Mathlib.Tactic.Linarith

/-! Follow the hidden part of one removed template. At every later step
it is even and supported on the wall at which its coefficient is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ q : ℝ} {S : LatticeFamily}
    {I : Type} [Fintype I] [FiniteDimensional ℝ (low Q Δ q)] {c : Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (R : Spacing)
    (e : OrthonormalBasis I ℝ (low Q Δ q))
    (F : I → readings (chamber 0 c)) (Y : I → readings (remote 0 unit))
    (m : ℕ) (r : ℕ → ℕ) (a : ℕ) (x : I → ℝ)

/-- The state at level a+1+l of the template inserted at level a. -/
def cellState (l : ℕ) : Ω → ℝ :=
  hiddenAt m r (lowAt hν hS R e F ∘ r) (coefAt hν hS R e F Y ∘ r) (a+1)
    (fromWall (r (a+1)) (gather (r a) m (lowAt hν hS R e F (r a) x))) l

theorem cellState_zero :
    cellState hν hS R e F Y m r a x 0 =
      fromWall (r (a+1)) (gather (r a) m (lowAt hν hS R e F (r a) x)) := rfl

theorem cellState_succ (l : ℕ) :
    cellState hν hS R e F Y m r a x (l+1) =
      descend m (r (a+1+l)) (r (a+1+l+1)) (lowAt hν hS R e F (r (a+1+l)))
        (coefAt hν hS R e F Y (r (a+1+l)) (cellState hν hS R e F Y m r a x l))
        (cellState hν hS R e F Y m r a x l) := rfl

theorem kernelAt_eq (l : ℕ) :
    kernelAt m r (lowAt hν hS R e F ∘ r) (coefAt hν hS R e F Y ∘ r) a x l =
      coefAt hν hS R e F Y (r (a+1+l)) (cellState hν hS R e F Y m r a x l) := rfl

variable {hν hS R m r}

include hν in
private theorem on_wall (hm : 8 ≤ width m) (hs : Steps m (17*width m) r r (fun j => m*r j))
    {j : ℕ} {X : Ω → ℝ} (hX : X ∈ Even ν) (hd : DependsOn X (box (2*r j) : Set Site)) :
    fromWall (r (j+1)) (gather (r j) m X) ∈ Even ν ∧
      DependsOn (fromWall (r (j+1)) (gather (r j) m X)) (box (r (j+1)) : Set Site) := by
  have he := Even.gather hν hX (r j) m
  have h₂ : 2 ≤ m := by unfold width at hm; omega
  have h₃ : r j*m+2*r j ≤ r (j+1) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _).trans (hs.inside j)
  exact ⟨Even.wall hν he _,wall_support he.2.measurable (gather_support hd h₃)
    (hs.positive (j+1)) le_rfl⟩

theorem cellState_supported (hm : 8 ≤ width m) (hs : Steps m (17*width m) r r (fun j => m*r j))
    (l : ℕ) :
    cellState hν hS R e F Y m r a x l ∈ Even ν ∧
      DependsOn (cellState hν hS R e F Y m r a x l) (box (r (a+1+l)) : Set Site) := by
  induction l with
  | zero =>
    rw [cellState_zero]
    exact on_wall (hν := hν) hm hs (j := a) (lowAt_even hν hS e F (hs.positive a) x)
      (lowAt_support hν hS e F (hs.positive a) x)
  | succ l ih =>
    rw [cellState_succ]
    refine on_wall (hν := hν) hm hs (j := a+1+l)
      (Even.sub ih.1 (lowAt_even hν hS e F (hs.positive _) _)) ?_
    intro σ τ hστ
    exact congrArg₂ (· - ·) (ih.2.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega))) hστ)
      (lowAt_support hν hS e F (hs.positive _) _ hστ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
