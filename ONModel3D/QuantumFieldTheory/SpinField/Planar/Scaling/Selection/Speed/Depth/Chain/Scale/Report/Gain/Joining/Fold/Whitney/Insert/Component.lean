module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price

/-! The derivative multiplying a transported insertion is evaluated on its original coordinate. A bounded direction may vary with the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1400000

open Filter Asymptotics Finset Meet WordJet PowerSeries
open Selection.Path.Series (Family)
open Selection.Path.Move (Agree)
open Selection.Path.Secant (derivative)
open Meet.Green (Controlled)
open Lag.Recenter (Span row positive window_radius)
open scoped Classical Topology

variable {σ : Type*} {I X : Type} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (B : Module.Basis I ℝ X) (i : I)
    {f : Filter σ} {a : σ → ℝ} {R T : Family σ X X}
    {x y z : σ → X}

omit [Fintype I] in
theorem component_control (h : Controlled f (Lag.Recenter.radius a) (derivative R))
    (hz : ∀ᶠ u in f, ‖z u‖ ≤ 1) :
    Controlled f (Lag.Recenter.radius a) (fun u => Lag.component B (R u) i (z u)) := by
  let L := (B.coord i).toContinuousLinearMap
  intro k ε hε
  refine IsBigO.trans (IsBigO.of_bound ‖L‖ ?_) (h k ε hε)
  filter_upwards [hz] with u hu
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v => ?_
  change ‖L ((R u).derivSeries k v (z u))‖ ≤ _
  refine (L.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
  refine (((R u).derivSeries k v).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (((R u).derivSeries k).le_opNorm v)

omit [Fintype I] in
theorem component_value (R : Family σ X X) (x z : σ → X) :
    value (fun u => Profile.ray (Lag.component B (R u) i (z u)) (x u)) =
      fun m u => (B.coord i).toContinuousLinearMap (jet (derivative R) m x u (z u)) := by
  funext m u
  simp only [value,WordJet.read,Lag.component_coeff,Meet.jet_eq_sum,Meet.term,
    _root_.sum_apply,map_sum]
  rfl

omit [Fintype I] in
theorem component (ha : PositiveScale f a)
    (hr : Controlled f (Lag.Recenter.radius a) (derivative R))
    (ht : Controlled f (Lag.Recenter.radius a) (derivative T))
    (hx : x =O[f] a) (hy : y =O[f] a) (hz : ∀ᶠ u in f, ‖z u‖ ≤ 1)
    (h : Agree f a (fun m u => jet (derivative R) m x u (z u))
      (fun m u => jet (derivative T) m y u (z u))) :
    Compared f a (fun u => Profile.ray (Lag.component B (R u) i (z u)) (x u))
      (fun u => Profile.ray (Lag.component B (T u) i (z u)) (y u)) := by
  refine ⟨⟨1,ray_cost ha hx (component_control B i hr hz)⟩,
    ⟨1,ray_cost ha hy (component_control B i ht hz)⟩,?_⟩
  rw [component_value,component_value]
  exact h.linear (B.coord i).toContinuousLinearMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
