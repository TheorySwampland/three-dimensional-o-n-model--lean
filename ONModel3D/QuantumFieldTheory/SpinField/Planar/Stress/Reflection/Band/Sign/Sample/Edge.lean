module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume

/-! # Spin and bond weights before averaging the two signs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Sample

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open Band.Path
open LayerBridge.Twist
open Classical

open NonGaussian.Threshold (betaChi_pos)

variable {Ω : Finset Site}

def component (u : Pattern 2 Ω) (x : Node Ω) := (u x.2).val x.1

def amplitudes (u : Pattern 2 Ω) (x : Node Ω) := Model.amplitude ∅ ∅ x.1 u x.2

theorem radius_abs (u : Pattern 2 Ω) (x : Node Ω) :
    radius (amplitudes u) x = |component u x| := by
  change radius (Model.amplitude ∅ ∅ x.1 u) x.2 = _
  rw [← Band.Sign.Partition.angle_eq]
  simp [angle, component]

def rotate (τ : Node Ω → Bool) : Pattern 2 Ω ≃ₜ Pattern 2 Ω :=
  signAction (fun x => τ (0,x)) (fun x => τ (1,x))

def pick (u : Pattern 2 Ω) : Equiv.Perm (Node Ω → Bool) :=
  Equiv.piCongrRight fun x => adjustSign (component u x)

theorem coordinate (u : Pattern 2 Ω) (τ : Node Ω → Bool) (x : Node Ω) :
    component (rotate (pick u τ) u) x = signedCoordinate (amplitudes u) τ x := by
  rw [signedCoordinate, radius_abs, adjustSign_apply]
  rcases x with ⟨i, x⟩
  fin_cases i
  · exact planarSigns_first _ _ _
  · exact planarSigns_second _ _ _

theorem free_weight (u : Pattern 2 Ω) :
    ONModel3D.weight betaChi Ω 0 u =
      ∏ e : Bond Ω, Real.exp (betaChi *
        (component u ((graph (full Ω)).left e) * component u ((graph (full Ω)).right e))) := by
  rw [← Stiffness.PlaneSum.freeGraph_weight betaChi_pos.le Ω]
  change XY.angleWeight (Bridge.freeGraph betaChi_pos.le Ω).charge (fun _ => betaChi) 1 _ = _
  rw [← Angle.freeGraph_eq Ω betaChi_pos.le, planar_graph, Critical.Amplitude.coords_points]
  rw [← Real.exp_sum, Fintype.sum_prod_type_right]
  unfold planarWeight
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [Fin.sum_univ_two, mul_add]
  rfl

def readWeight (ω : BondState Ω) (u : Pattern 2 Ω) : ℝ :=
  kernel ω (fillRegion Ω (exterior 0) u) * ONModel3D.weight betaChi Ω 0 u

theorem readWeight_eq (ω : BondState Ω) (u : Pattern 2 Ω) :
    readWeight ω u =
      ∏ e : Bond Ω, Tail.FK.edge betaChi (component u ((graph (full Ω)).left e))
        (component u ((graph (full Ω)).right e)) (flat ω e) := by
  rw [readWeight, mul_comm, free_weight, kernel]
  simp only [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  have hx : fillRegion Ω (exterior 0) u e.val.1 = u (Angle.start Ω e) := by
    rw [fillRegion, dite_eq_left (XY.Current.mem_internal.mp e.property).1]
    rfl
  have hy : fillRegion Ω (exterior 0) u (target e.val) = u (Angle.stop Ω e) := by
    rw [fillRegion, dite_eq_left (XY.Current.mem_internal.mp e.property).2]
    rfl
  simp only [opening, hx, hy]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Sample
end
