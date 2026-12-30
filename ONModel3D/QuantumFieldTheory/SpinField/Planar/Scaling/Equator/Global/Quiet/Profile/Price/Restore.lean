module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Paid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Partition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Restore an erased nonnegative source while keeping the same
local price. The reciprocal weight is part of the representative,
and its partition ratio is at most one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction.WallGate Stress.Fixed.Gap.Screen

variable {Ω D I : Finset Site} {a v : Site → ℝ} {M : ℝ} {X : Observable}

theorem mass_increase (D : Finset Site) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    mass D a ≤ mass D (a+v) := by
  rcases D.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · subst D
    simp [mass,weight,Positive.Exterior.signal]
  let o : ↥D := ⟨i,hi⟩
  rw [mass_formula o,mass_formula o]
  have hp := XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le D D
  exact div_le_div_of_nonneg_right
    (Dose.Z_mono (first o) (last o) hp ha (le_add_of_nonneg_right hv))
    (Dose.Z_pos (first o) (last o) (XY.freeCoupling betaChi D D) 0).le

theorem mean_restore (hi : I ⊆ D) (hs : ∀ z ∉ I, v z = 0) (a : Site → ℝ) (X : Observable) :
    mean D (a+v) (X * weight I (-v)) = mean D a X * (mass D a / mass D (a+v)) := by
  have hz : ∀ z ∉ I, (-v) z = 0 := fun z h => by rw [Pi.neg_apply,hs z h,neg_zero]
  have he (σ) : weight I (-v) σ * weight D (a+v) σ = weight D a σ := by
    rw [weight_eq hi hz,← Shield.weight_mul,add_neg_cancel_right]
  rw [mean_eq,mean_eq,← mul_div_assoc,div_mul_cancel₀ _ (mass_pos _ _).ne']
  simp only [Pi.mul_apply,mul_assoc,he]

theorem Charged.restore (h : Charged Ω D I a X M) (hi : I ⊆ D) (hd : D ⊆ Ω)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hs : ∀ z ∉ I, v z = 0) :
    Charged Ω D I (a+v) (X * weight I (-v)) M := by
  obtain ⟨P,hP,hp,h₀,h₁⟩ := h.representative
  have hb := weight_bounded I (-v)
  have hw : DependsOn (weight I (-v)) (I : Set Site) :=
    weight_support I fun z hz => by rw [Pi.neg_apply,hs z hz,neg_zero]
  refine ⟨h.bounded.mul hb,fun _ _ e => congrArg₂ (· * ·) (h.support e) (hw e),
    P * weight I (-v),hP.mul hb,fun _ _ e => congrArg₂ (· * ·) (hp e) (hw e),?_,?_⟩
  · have he : (fun σ => |(P * weight I (-v)) σ|) =
        (fun σ => |P σ|) * weight I (-v) := by
      funext σ
      rw [Pi.mul_apply,abs_mul,abs_of_pos (weight_pos ..)]
      rfl
    rw [he,mean_restore hi hs]
    exact (mul_le_of_le_one_right (mean_abs_nonneg ..)
      ((div_le_one (mass_pos ..)).mpr (mass_increase D ha hv))).trans h₀
  intro Y hY hy
  rw [mul_right_comm X,mul_right_comm P,mean_restore (hi.trans hd) hs,
    mean_restore (hi.trans hd) hs,h₁ Y hY hy]

theorem Paid.restore (h : Paid I a X M) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hs : ∀ z ∉ I, v z = 0) :
    Paid I (a+v) (X * weight I (-v)) M :=
  ⟨fun hi hd => (h.charge hi hd).restore hi hd ha hv hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
