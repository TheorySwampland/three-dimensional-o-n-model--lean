module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Column

/-! Predicting the interior preparation at the wall before the grid sum
has no effect on any of the later coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress Stress.Fixed NonGaussian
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

private theorem after_sub {i j : ℕ} {X Y : Ω → ℝ}
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    fromWall j (gather i m (fun σ => X σ-Y σ)) =
      fromWall j (gather i m X) - fromWall j (gather i m Y) := by
  have he : gather i m (fun σ => X σ-Y σ) = fun σ => gather i m X σ-gather i m Y σ := by
    funext σ
    simp only [gather,sum_sub_distrib]
  rw [he]
  funext σ
  exact integral_sub ((gather_bounded _ _ hx).integrable _) ((gather_bounded _ _ hy).integrable _)

theorem rawAt_kernel (hm : 8 ≤ width m) (hs : Steps m (17*width m) r r (fun j => m*r j))
    (l : ℕ) :
    kernelAt m r (rawAt hν hS R e F ∘ r) (coefAt hν hS R e F Y ∘ r) a x l =
      kernelAt m r (lowAt hν hS R e F ∘ r) (coefAt hν hS R e F Y ∘ r) a x l := by
  have hwall (j : ℕ) (z : I → ℝ) :
      fromWall (r (j+1)) (gather (r j) m (rawAt hν hS R e F (r j) z)) =
      fromWall (r (j+1)) (gather (r j) m (lowAt hν hS R e F (r j) z)) := by
    have hm' : 2 ≤ m := by unfold width at hm; omega
    rw [← rawAt_wall]
    exact (gather_wall (Even.bounded (rawAt_even hν hS R e F _ _))
      (by have := hs.positive j; omega)
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _).trans (hs.inside j))).symm
  rw [kernelAt_eq,kernelAt]
  apply congrArg (coefAt hν hS R e F Y (r (a+1+l)))
  induction l with
  | zero => exact hwall a x
  | succ l ih =>
    have hx := (cellState_supported (hν := hν) (hS := hS) (R := R) e F Y a x hm hs l).1
    simp only [Function.comp_apply] at ih
    rw [hiddenAt,cellState_succ]
    simp only [ih,Function.comp_apply,descend]
    rw [after_sub m (Even.bounded hx) (Even.bounded (rawAt_even hν hS R e F _ _)),
      after_sub m (Even.bounded hx)
        (Even.bounded (lowAt_even hν hS e F (hs.positive (a+1+l)) _)),hwall]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
