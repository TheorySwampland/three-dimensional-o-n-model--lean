module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Angle
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Cost
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Aligned

/-! An exact product parametrization of the two wired angles. The first
coordinate is the angle of the second root relative to the first.
The final Haar variable is a common rotation and drops out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge
open StatisticalMechanics.FixedCenter.Four.Word (constant_one constant)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (root)

variable {V E : Type}

def coordinates (V : Type) : (Circle × (V → Circle) × Circle) →* (Option (Option V) → Circle) where
  toFun p i := i.elim p.2.2 (fun j => j.elim (p.1 * p.2.2) (fun x => p.2.1 x * p.2.2))
  map_one' := by
    funext i
    rcases i with _ | (_|x) <;> simp
  map_mul' := by
    intro p q
    funext i
    rcases i with _ | (_|x) <;> simp [mul_mul_mul_comm]

theorem continuous_coordinates (V : Type) : Continuous (coordinates V) := by
  apply continuous_pi
  rintro (_|(_|x))
  · exact continuous_snd.snd
  · exact continuous_fst.mul continuous_snd.snd
  · exact ((continuous_apply x).comp continuous_snd.fst).mul continuous_snd.snd

theorem coordinates_surjective (V : Type) : Function.Surjective (coordinates V) := by
  intro θ
  refine ⟨(θ (some none) / θ none, (fun x => θ (some (some x)) / θ none), θ none), ?_⟩
  funext i
  rcases i with _ | (_|x) <;> simp [coordinates]

variable [Fintype V]

theorem integral_roots {H : (Option (Option V) → Circle) → ℂ} (hH : Continuous H) :
    (∫ θ, H θ ∂XY.product (Option (Option V))) =
      ∫ u, ∫ z, ∫ b, H (coordinates V (u,z,b)) ∂XY.uniform ∂XY.product V ∂XY.uniform := by
  have hm : MeasurePreserving (coordinates V)
      (XY.uniform.prod ((XY.product V).prod XY.uniform)) (XY.product (Option (Option V))) :=
    MonoidHom.measurePreserving (continuous_coordinates V) (coordinates_surjective V) (by simp)
  have hc : Continuous fun x => H (coordinates V x) := hH.comp (continuous_coordinates V)
  rw [← hm.map_eq, integral_map hm.aemeasurable hH.aestronglyMeasurable,
    integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hcu : Continuous fun p : (V → Circle) × Circle => H (coordinates V (u,p)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  exact integral_prod _ (hcu.integrable_of_hasCompactSupport (.of_compactSpace _))

variable [DecidableEq V] [Fintype E] (g : NonGaussian.Bridge.Graph V E) (A B : Finset V)

def law (u : Circle) : ℝ :=
  Twist.joint A B (XY.angleWeight g.charge g.coupling 1) 1 (fun _ => u)

theorem continuous_law : Continuous (law g A B) :=
  (Twist.continuous_joint A B (XY.continuous_angleWeight _ _ _) 1).comp
    (continuous_pi fun _ => continuous_id)

omit [Fintype V] in
theorem weight_root (u : Circle) (z : V → Circle) (b : Circle) :
    XY.angleWeight (identify g (root A B)).charge g.coupling 1 (coordinates V (u,z,b)) =
      XY.angleWeight g.charge g.coupling 1
        (Twist.fixAngles (A ∪ B) (Twist.fixAngles A 1 (fun _ => u)) z) := by
  let w := Twist.fixAngles (A ∪ B) (Twist.fixAngles A 1 (fun _ => u)) z
  have hw (x : V) : coordinates V (u,z,b) (root A B x) = w x * b := by
    by_cases ha : x ∈ A
    · simp [coordinates, root, ha, w, Twist.fixAngles]
    by_cases hb : x ∈ B <;> simp [coordinates, root, ha, hb, w, Twist.fixAngles]
  have he (e : E) : (identify g (root A B)).charge e (coordinates V (u,z,b)) = g.charge e w := by
    change coordinates V _ (root A B (g.left e)) / coordinates V _ (root A B (g.right e)) =
      w (g.left e) / w (g.right e)
    rw [hw, hw, mul_div_mul_right_eq_div]
  simp only [XY.angleWeight, he]
  rfl

def source (V : Type) : XY.Charge (Option (Option V)) :=
  XY.evaluation none / XY.evaluation (some none)

omit [Fintype V] [DecidableEq V] in
theorem source_coordinates (u : Circle) (z : V → Circle) (b : Circle) (n : ℕ) :
    (source V ^ n) (coordinates V (u,z,b)) = u⁻¹ ^ n := by
  rw [ContinuousMonoidHom.pow_apply]
  change (b / (u * b)) ^ n = _
  rw [div_mul_eq_div_div_swap, div_self', one_div]

/-- The ordinary Fourier coefficients of the relative angle density
are exactly the unnormalized harmonics on the identified graph. -/
theorem mode_eq (n : ℕ) :
    mode (law g A B) n =
      (XY.coefficient (identify g (root A B)).charge g.coupling (source V ^ n) : ℂ) := by
  rw [← constant_one, constant]
  have hc : Continuous fun θ => ((source V ^ n) θ : ℂ) *
      (XY.angleWeight (identify g (root A B)).charge g.coupling 1 θ : ℂ) :=
    (continuous_subtypeVal.comp (map_continuous _)).mul
      (Complex.continuous_ofReal.comp (XY.continuous_angleWeight _ _ _))
  rw [integral_roots hc]
  simp only [source_coordinates, weight_root, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_complex_ofReal]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
