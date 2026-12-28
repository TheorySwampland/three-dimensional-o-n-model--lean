module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Wire
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative

/-! # The first wired Fourier coefficient as an angular integral -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

open Scaling.Thermal.Ring Scaling.Thermal.Ring.Patch
open Susceptibility.Average.Rotor (relative integral_relative)

namespace RootAngle

variable {V E : Type}

/-- Product disintegration over the free angle on the second root. -/
private def splitAngle (V : Type) : (Option V → Circle) →* (Circle × (V → Circle)) where
  toFun z := (z none, fun x => z (some x))
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem split_integral [Fintype V] (f : Circle × (V → Circle) → ℝ) (hc : Continuous f) :
    (∫ z, f (splitAngle V z) ∂XY.product (Option V)) =
      ∫ a, ∫ z, f (a, z) ∂XY.product V ∂XY.uniform := by
  have hu : Function.Surjective (splitAngle V) := by
    rintro ⟨a, z⟩
    exact ⟨fun i => i.elim a z, rfl⟩
  have hh : Continuous (splitAngle V) :=
    (continuous_apply none).prodMk (continuous_pi fun x => continuous_apply (some x))
  have hm : MeasurePreserving (splitAngle V) (XY.product (Option V))
      (XY.uniform.prod (XY.product V)) := MonoidHom.measurePreserving hh hu (by simp)
  rw [← integral_map hm.aemeasurable hc.aestronglyMeasurable, hm.map_eq]
  exact integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

variable [DecidableEq V]

private def fixedAngles (S T : Finset V) (a : Circle) (z : V → Circle) :=
  fixAngles (S ∪ T) (fixAngles S 1 (fun _ => a)) z

private theorem fixed_continuous (S T : Finset V) :
    Continuous (fun p : Circle × (V → Circle) => fixedAngles S T p.1 p.2) :=
  (continuous_fixAngles (S ∪ T)).comp
    (((continuous_fixAngles S).comp (continuous_const.prodMk
      (continuous_pi fun _ => continuous_fst))).prodMk continuous_snd)

private theorem fixed_relative (S T : Finset V)
    (z : Option (Option V) → Circle) (x : V) :
    fixedAngles S T (relative (Option V) z none)
      (fun x => relative (Option V) z (some x)) x = z (root S T x) / z none := by
  by_cases hs : x ∈ S
  · simp [fixedAngles, fixAngles, hs, root]
  by_cases ht : x ∈ T <;> simp [fixedAngles, fixAngles, hs, ht, root, relative]

variable [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem split_weight (g : Bridge.Graph V E) (S T : Finset V)
    (z : Option (Option V) → Circle) :
    XY.angleWeight (identify g (root S T)).charge g.coupling 1 z =
      XY.angleWeight g.charge g.coupling 1 (fixedAngles S T
        (relative (Option V) z none) (fun x => relative (Option V) z (some x))) := by
  have he (e : E) : (identify g (root S T)).charge e z =
      g.charge e (fixedAngles S T (relative (Option V) z none)
        (fun x => relative (Option V) z (some x))) := by
    let u := fixedAngles S T (relative (Option V) z none)
      (fun x => relative (Option V) z (some x))
    change z (root S T (g.left e)) / z (root S T (g.right e)) = u (g.left e) / u (g.right e)
    unfold u
    rw [fixed_relative, fixed_relative, div_div_div_cancel_right]
  simp only [XY.angleWeight, he]

/-- Relative angular expectations after identifying the two source sets. -/
theorem integral_split (g : Bridge.Graph V E) (S T : Finset V)
    {f : Circle → ℝ} (hf : Continuous f) :
    (∫ z, f (z (some none) / z none) *
      XY.angleWeight (identify g (root S T)).charge g.coupling 1 z
        ∂XY.product (Option (Option V))) =
    ∫ a, f a * joint S T (XY.angleWeight g.charge g.coupling 1) 1 (fun _ => a) ∂XY.uniform := by
  let G (p : Circle × (V → Circle)) :=
    f p.1 * XY.angleWeight g.charge g.coupling 1 (fixedAngles S T p.1 p.2)
  have hc : Continuous G :=
    (hf.comp continuous_fst).mul ((XY.continuous_angleWeight _ _ _).comp (fixed_continuous S T))
  have hh : Continuous (fun z : Option V → Circle => G (splitAngle V z)) :=
    hc.comp ((continuous_apply none).prodMk (continuous_pi fun x => continuous_apply (some x)))
  simp only [split_weight]
  refine (integral_relative hh).trans ((split_integral G hc).trans ?_)
  simp only [G, integral_const_mul, joint, pinned, fixedAngles]

def profile (g : Bridge.Graph V E) (S T : Finset V) (a : Circle) : ℝ :=
  joint S T (XY.angleWeight g.charge g.coupling 1) 1 (fun _ => a)

theorem tau_angular (g : Bridge.Graph V E) (S T : Finset V) :
    τ g S T = (∫ a, XY.re a * profile g S T a ∂XY.uniform) /
      ∫ a, profile g S T a ∂XY.uniform := by
  have he (z : Option (Option V) → Circle) :
      XY.re ((XY.evaluation none / XY.evaluation (some none) :
        XY.Charge (Option (Option V))) z) = XY.re (z (some none) / z none) := by
    change XY.re (z none / z (some none)) = _
    rw [← inv_div]
    simp only [XY.re, Circle.coe_inv_eq_conj, Complex.conj_re]
  have hd := integral_split g S T (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at hd
  rw [τ, XY.fourier, XY.coefficient, XY.partition, hd]
  simp only [he]
  exact congrArg₂ (· / ·) (integral_split g S T XY.continuous_re) rfl

end RootAngle

/-- Haar mass of the two pinned cores, of relative angle `a`. -/
def relativeMass (Ω S T : Finset Site) (a : Circle) : ℝ :=
  joint (region Ω S) (region Ω T)
    (graphWeight (Angle.start Ω) (Angle.stop Ω) (fun _ => betaChi)) 1 (fun _ => a)

theorem wire_eq (Ω S T : Finset Site) :
    wire Ω S T =
      (∫ a, XY.re a * relativeMass Ω S T a ∂XY.uniform) /
        ∫ a, relativeMass Ω S T a ∂XY.uniform := by
  rw [wire, RootAngle.tau_angular]
  simp only [relativeMass, Angle.freeGraph_eq Ω NonGaussian.Threshold.betaChi_pos.le,
    RootAngle.profile]
  rfl

theorem continuous_relativeMass (Ω S T : Finset Site) : Continuous (relativeMass Ω S T) :=
  (continuous_joint _ _ (continuous_graphWeight _ _ _) 1).comp (continuous_pi fun _ => continuous_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
