module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle.Word
import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The unitary rotation of a smeared state can be evaluated by
pulling the scalar windows back. The parameter derivative of their
product is the sum with one angular variation at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space plane plane_add plane_deriv plane_zero plane_mulVec planeFrame
  plane_orthogonal turn turn_state Good state)
variable {ι : Type} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {i j : Fin 3} {n : ℕ} {f : Fin n → RealTest} {a : Block} {A : Table ι}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationConfigEquiv rotationConfigEquiv_apply measurePreserving_rotationConfigEquiv)

def turnedWeight (i j : Fin 3) (f : Fin n → RealTest) (θ : ℝ) (z : Config 2 n) : ℝ :=
  ∏ k, f k (plane i j (-θ) (z k))

def angleWeight (i j : Fin 3) (f : Fin n → RealTest) (θ : ℝ) (z : Config 2 n) : ℝ :=
  ∑ k, turnedWeight i j (angleLeg i j f k) θ z

theorem continuous_plane (i j : Fin 3) :
    Continuous (fun p : ℝ × Point 2 => plane i j p.1 p.2) := by
  unfold plane
  fun_prop

theorem continuous_turnedWeight (i j : Fin 3) (f : Fin n → RealTest) :
    Continuous (fun p : ℝ × Config 2 n => turnedWeight i j f p.1 p.2) :=
  continuous_finsetProd _ fun k _ => (f k).continuous.comp
    ((continuous_plane i j).comp (continuous_fst.neg.prodMk
      ((continuous_apply k).comp continuous_snd)))

theorem continuous_angleWeight (i j : Fin 3) (f : Fin n → RealTest) :
    Continuous (fun p : ℝ × Config 2 n => angleWeight i j f p.1 p.2) :=
  continuous_finsetSum _ fun _ _ => continuous_turnedWeight i j _

private theorem leg_mass (i j : Fin 3) (f : Fin n → RealTest) (k : Fin n)
    (θ : ℝ) (z : Config 2 n) :
    turnedWeight i j (angleLeg i j f k) θ z =
      (∏ l ∈ Finset.univ.erase k, f l (plane i j (-θ) (z l))) *
        angleTest i j (f k) (plane i j (-θ) (z k)) := by
  unfold turnedWeight angleLeg
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Function.update_self]
  refine congrArg (· * _) (Finset.prod_congr rfl fun l hl => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem turnedWeight_deriv (hij : i ≠ j) (f : Fin n → RealTest) (z : Config 2 n) (θ : ℝ) :
    HasDerivAt (fun t => turnedWeight i j f t z) (angleWeight i j f θ z) θ := by
  simp only [angleWeight, leg_mass]
  exact HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun k t => f k (plane i j (-t) (z k)))
    (f' := fun k => angleTest i j (f k) (plane i j (-θ) (z k)))
    (fun k _ => angleTest_deriv hij (f k) (z k) θ)

theorem turn_window (hc : G.IsConformal (fun _ => Δ)) (hij : i ≠ j)
    (l : Fin n → Fin 2) (hf : Valid f) (θ : ℝ) :
    turn G Δ i j θ (window G Δ l f) =
      ∫ z : Config 2 n, turnedWeight i j f θ z • state G Δ l z := by
  let e : Config 2 n ≃L[ℝ] Config 2 n :=
    rotationConfigEquiv (planeFrame i j θ) (plane_orthogonal hij θ)
  have hp := (measurePreserving_rotationConfigEquiv (n := n) _
      (plane_orthogonal hij θ)).integral_comp'
    (f := e.toHomeomorph.toMeasurableEquiv)
    (fun z => turnedWeight i j f θ z • state G Δ l z)
  change (∫ z : Config 2 n, turnedWeight i j f θ (e z) • state G Δ l (e z)) = _ at hp
  rw [window, ← (turn G Δ i j θ).integral_comp_comm (integrable hc l hf)]
  refine Eq.trans ?_ hp
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  have he : e z = plane i j θ ∘ z := funext fun k => plane_mulVec _ _ _ _
  rw [he, turnedWeight, map_smul]
  simp only [Function.comp_apply, ← plane_add hij, neg_add_cancel, plane_zero]
  by_cases h : (∏ k, f k (z k)) = 0
  · simp only [h, zero_smul]
  have hz : Good z := hf.good fun k =>
    subset_tsupport _ (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ _)))
  rw [turn_state hc hij θ l hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
