module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! # Fixed-angle weights in ambient free volumes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

variable {Ω D S T : Finset Site}

theorem continuous_W (D : Finset Site) : Continuous (W D) :=
  continuous_graphWeight _ _ _

theorem W_pos (D : Finset Site) (z : ↥D → Circle) : 0 < W D z := Real.exp_pos _

theorem p_pos (D S : Finset Site) : 0 < p D S :=
  marginal_pos _ (continuous_W D) (W_pos D) _

theorem W_eq_induced (o : ↥Ω) : W Ω = induced betaChi o Ω := by
  funext z
  obtain ⟨η, rfl⟩ := (XY.points ↥Ω).surjective z
  rw [W, Angle.freeGraph_eq Ω NonGaussian.Threshold.betaChi_pos.le, induced_weight _ _ (Finset.Subset.refl Ω)]
  exact Stiffness.PlaneSum.freeGraph_weight NonGaussian.Threshold.betaChi_pos.le Ω η

def points (Ω : Finset Site) (σ : SpinConfiguration 2) (i : ↥Ω) : Circle :=
  XY.point (σ i.val)

private theorem applyPins_eq (Ω S T : Finset Site) (t : Circle)
    (σ : SpinConfiguration 2) (η : Pattern 2 Ω) :
    fixAngles (region Ω S ∪ region Ω T) (fixAngles (region Ω S) (fun _ => t) (points Ω σ))
      (XY.points ↥Ω η) = XY.points ↥Ω (applyPins Ω S T t σ η) := by
  funext i
  change (if i ∈ region Ω S ∪ region Ω T then _ else XY.point (η i)) =
    XY.point (applyPins Ω S T t σ η i)
  by_cases hs : i.val ∈ S
  · simp [applyPins, hs, fixAngles]
  by_cases ht : i.val ∈ T <;> simp [applyPins, hs, ht, fixAngles, points]

theorem joint_mass (o : ↥Ω) (h : D ⊆ Ω) (S T : Finset Site) (t : Circle)
    (σ : SpinConfiguration 2) :
    joint (region Ω S) (region Ω T) (induced betaChi o D) (fun _ => t) (points Ω σ) =
      mass D S T t σ := by
  rw [joint, pinned, ← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  have hc : Continuous fun η => ONModel3D.weight betaChi D 0 (applyPins D S T t σ η) :=
    (continuous_weight _ _ _).comp
      ((continuous_applyPins D S T t).comp (continuous_const.prodMk continuous_id))
  refine Eq.trans ?_ (XY.integral_restrict_reference h hc)
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [applyPins_eq, induced_weight betaChi o h]
  rfl

theorem pinned_mass (o : ↥Ω) (h : D ⊆ Ω) (T : Finset Site) (t : Circle)
    (σ : SpinConfiguration 2) :
    pinned (region Ω T) (induced betaChi o D) (points Ω σ) = mass D ∅ T t σ := by
  rw [← joint_mass o h, joint, show region Ω ∅ = ∅ from by ext; simp, Finset.empty_union]
  have he : fixAngles ∅ (fun _ => t) (points Ω σ) = points Ω σ := by
    funext i
    simp [fixAngles]
  rw [he]

theorem sample_raw (o : ↥Ω) {s : ℕ} {c : Site} (h : outer s c ⊆ Ω)
    (S : Finset Site) (t : Circle) :
    sample Ω (raw s c S t) =
      given (region Ω S) (region Ω (wall s c)) (induced betaChi o (outer s c)) (fun _ => t) := by
  funext z
  let σ := fillRegion Ω (exterior (N := 2) 0) ((XY.points ↥Ω).symm z)
  have he : points Ω σ = z := by
    funext i
    rw [points, show σ i.val = XY.point.symm (z i) from by
      unfold σ
      rw [fillRegion, dite_eq_left i.property]
      rfl, Homeomorph.apply_symm_apply]
  change raw s c S t σ = _
  conv_rhs => arg 5; rw [← he]
  rw [given, joint_mass _ h, pinned_mass _ h _ t]
  rfl

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
