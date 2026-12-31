module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Collect

/-! Recover the observation polynomial from the raw graph readings.
The cancellation of the change of parameter is needed only after
summing the full family, and may use a different target algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion

open MeasureTheory Finset Reference.Observation
open scoped Classical

variable {n : ℕ} {I : Type} [Fintype I]
    (G : Grid n I) (Q : FieldLaw 2) (b : Fin n → I → ℝ)

open Translation.Vacuum

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (H : Reference.Gas (Fin n)) (φ : A →ₗ[ℂ] ℂ) (Y : Finset (Fin n) → A)

theorem partition
    (h₀ : Y ∅ = 1) (hprod : ∀ S T, H.Apart S T → Y (S ∪ T) = Y S * Y T)
    (hread : ∀ S, (φ (Y S)).re = ∑ a : S → I, reading G Q S a * weight b S a) :
    (φ ((blocks H).partition Y (pieces H univ))).re = G.polynomial Q b := by
  rw [← regroup H univ Y h₀ (fun S _ T _ h =>
    (congrArg Y (show _ = S ∪ T by ext i; simp)).trans (hprod S T h)),map_sum,Complex.re_sum,polynomial]
  exact sum_congr rfl fun S _ => hread S

theorem converted
    (h₀ : Y ∅ = 1) (hprod : ∀ S T, H.Apart S T → Y (S ∪ T) = Y S * Y T)
    (D : ∀ S : Finset (Fin n), (S → I) → A)
    (hY : ∀ S, Y S = ∑ a, ((weight b S a : ℝ) : ℂ) • D S a)
    (hD : ∀ S a, (φ (D S a)).re = reading G Q S a)
    (ψ : B →ₗ[ℂ] ℂ) (U : Finset (Fin n) → B)
    (h : (ψ ((blocks H).partition U (pieces H univ))).re =
      (φ ((blocks H).partition Y (pieces H univ))).re) :
    (ψ ((blocks H).partition U (pieces H univ))).re = G.polynomial Q b := by
  refine h.trans (partition G Q b H φ Y h₀ hprod ?_)
  intro S
  rw [hY,map_sum,Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_eq_mul,Complex.re_ofReal_mul,hD,mul_comm]

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
