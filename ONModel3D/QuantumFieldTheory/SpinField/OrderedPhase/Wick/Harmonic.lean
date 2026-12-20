module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Liouville
import Mathlib.Topology.Homeomorph.Lemmas

/-! A multilinear remainder vanishes if it annihilates the Laplacian
in one slot and tends to zero as that slot moves to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation
open Critical (RealTest)
open scoped Topology

theorem eq_zero_of_harmonic_slot {n : ℕ} {F : (Fin n → RealTest) →ₘₗ[ℝ] ℝ}
    (hF : Continuous F) (i : Fin n) (f : Fin n → RealTest)
    (hf : ∀ j, HasCompactSupport (⇑(f j)))
    (hh : ∀ g : RealTest, HasCompactSupport (⇑g) →
      F (Function.update f i (negativeLaplace g)) = 0)
    (ht : Tendsto (fun u : Point 2 =>
      F (Function.update f i ((f i).compSubConstCLM ℝ u))) (cocompact (Point 2)) (𝓝 0)) :
    F f = 0 := by
  let L : RealTest →L[ℝ] ℝ :=
    ⟨F.toLinearMap f i,hF.comp ((continuous_const (y := f)).update i continuous_id)⟩
  have hl (x : Newton.Space) : Newton.laplacian (fun z => L (shifted z (f i))) x = 0 := by
    rw [laplacian_shifted,← negativeLaplace_shifted,neg_eq_zero]
    exact hh (shifted x (f i)) ((hf i).comp_homeomorph (Homeomorph.subRight (-x.ofLp)))
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.trans (Homeomorph.neg (Point 2))
  have he : Tendsto e (cocompact Newton.Space) (cocompact (Point 2)) := e.map_cocompact.le
  have hz := eq_zero_of_harmonic_tendsto (smooth_shifted L (f i)) hl (ht.comp he) 0
  have h₀ : shifted 0 (f i) = f i := by
    apply SchwartzMap.ext
    intro y
    rw [shifted_apply]
    exact congrArg (⇑(f i)) (add_zero y)
  rw [h₀] at hz
  change F (Function.update f i (f i)) = 0 at hz
  rwa [Function.update_eq_self] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
