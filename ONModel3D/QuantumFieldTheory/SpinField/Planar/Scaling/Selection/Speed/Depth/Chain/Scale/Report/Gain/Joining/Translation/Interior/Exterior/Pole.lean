module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Prepend

/-! Translate a fixed finite template away from the inversion pole. The moving volume insertion contributes exactly the inverse sixth power of its distance to that pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open QFTInfra.Foundation (Point radius)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero)
open Spherical.Atlas (factorAt)
open Acceleration.Start.Conformal (Rule volumeLeg volume_product)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open scoped Classical

variable {q : ℕ} {J : Type} [CommRing J] [Algebra ℝ J]
    {K : Cloud (q+1) → J} {χ : ℝ → J} {x : Cloud q} {y t : Point 2}

set_option maxHeartbeats 800000

def reflected (x : Cloud q) (t : Point 2) : Cloud q := inv ∘ fun i => x i - t

theorem shifted_free (hx : Function.Injective x) (ht : t ∉ Set.range x) :
    Function.Injective (Fin.cons 0 (reflected x t) : Cloud (q+1)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,?_⟩
  · rintro ⟨i,hi⟩
    exact ht ⟨i,sub_eq_zero.mp (inv_eq_zero.mp hi)⟩
  exact (show Function.LeftInverse inv inv from inv_inv).injective.comp
    (fun _ _ he => hx (sub_left_inj.mp he))

theorem reflected_value (h : Acceleration.Start.Conformal.Rule K (volumeLeg q χ)) (hx : Function.Injective x)
    (ht : t ∉ Set.range x) (hy : y ∉ Set.range x) (hne : y ≠ t) :
    K (Fin.cons y x) = (QFTInfra.Foundation.radius (y-t))⁻¹ ^ 6 •
      ((∏ i, χ (factorAt (x i - t))) * K (Fin.cons (inv (y-t)) (reflected x t))) := by
  let z : Cloud (q+1) := Fin.cons y x
  have hz : Function.Injective z := Fin.cons_injective_iff.mpr ⟨hy,hx⟩
  let v := fun i => z i + -t
  have hv : Function.Injective v := fun _ _ he => hz (add_right_cancel he)
  have ho : ∀ i, v i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_ne_zero.mpr hne
    exact sub_ne_zero.mpr (fun h => ht ⟨j,h⟩)
  have he : inv ∘ v = (Fin.cons (inv (y-t)) (reflected x t) : Cloud (q+1)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  refine (h.shift hz (-t)).symm.trans ((h.invert hv ho).symm.trans ?_)
  rw [he,volume_product]
  change ((QFTInfra.Foundation.radius (y-t)^2)⁻¹)^3 • _ = _
  rw [← inv_pow,← pow_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
