module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Region

/-! # The average conditional covariance under a finite free law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Cell (information information_eq)
local notation "Ω" => SpinConfiguration 2

open NonGaussian.Bridge (freeGraph vacuum vacuum_pos)
open NonGaussian.Bridge.Prediction (mean fixedMean fixedVacuum fixedMoment density fixed_pos
  mean_cont mean_splice integral_moment observedSites mem_observedSites free_integral)
open Current.Lattice.Layer (plane plane_cont cost crossing defect defect_average
  inside continuous_inside given_region expField expField_inside load)

section

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) (T : Finset I) (p q : I → Fin 2 → ℝ)

theorem integral_defect :
    let F := fun η => Real.exp (plane p η)
    let G := fun η => Real.exp (plane q η)
    (∫ ξ, |mean g T (F * G) ξ - mean g T F ξ * mean g T G ξ| *
        density g 1 ξ ∂LeeYang.prior I 2) =
      ∫ ξ, |defect g T p q ξ| ∂LeeYang.prior I 2 := by
  intro F G
  have hF : Continuous F := (plane_cont p).rexp
  have hG : Continuous G := (plane_cont q).rexp
  have hC : Continuous (fun ξ => |mean g T (F * G) ξ - mean g T F ξ * mean g T G ξ|) :=
    ((mean_cont g T (hF.mul hG)).sub
    ((mean_cont g T hF).mul (mean_cont g T hG))).abs
  rw [← integral_moment g T hC]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [fixedMoment,mean_splice,integral_const_mul]
  change |mean g T (F*G) ξ - mean g T F ξ * mean g T G ξ| * fixedVacuum g T ξ 1 =
    |fixedMoment g T ξ (F*G) - mean g T F ξ * fixedMoment g T ξ G|
  rw [← abs_of_pos (fixed_pos g T ξ 1), ← abs_mul, sub_mul,mul_assoc]
  have he (H : (I → Spin 2) → ℝ) :
      mean g T H ξ * fixedVacuum g T ξ 1 = fixedMoment g T ξ H :=
    div_mul_cancel₀ _ (fixed_pos g T ξ 1).ne'
  rw [he,he]

end

theorem error_free (Λ T : Finset Site) (F G : C(Ω,ℝ)) :
    let g := freeGraph betaChi_pos.le Λ
    let t := observedSites Λ T
    let X := inside Λ F
    let Y := inside Λ G
    error (XY.freeLaw betaChi Λ).toMeasure (information (T : Set Site)) F G =
      (∫ ξ, |mean g t (X*Y) ξ - mean g t X ξ * mean g t Y ξ| *
        density g 1 ξ ∂LeeYang.prior ↥Λ 2) / vacuum g 1 := by
  intro g t X Y
  rw [information_eq,error_eq (given_region betaChi_pos.le Λ T F)
    (given_region betaChi_pos.le Λ T G) (given_region betaChi_pos.le Λ T (F*G))]
  have hm (H : C(Ω,ℝ)) : Continuous (fun σ : Ω =>
      mean g t (inside Λ H) fun x => σ x.val) :=
    (mean_cont _ _ (continuous_inside Λ H)).comp (continuous_pi fun x => continuous_apply x.val)
  refine (free_integral betaChi_pos.le Λ (((hm (F*G)).fun_sub ((hm F).fun_mul (hm G))).abs)).trans ?_
  refine congrArg (· / vacuum g 1) (integral_congr_ae (.of_forall fun η => ?_))
  have he : (fun x : ↥Λ => fillRegion Λ XY.aligned η x.val) = η := by
    funext x
    simp [fillRegion]
  dsimp only
  rw [he]
  rfl

theorem region (hS : IsRawField S) {b : Spacing} {f k : SpinTest 2}
    (hf : HasCompactSupport ⇑f) (hk : HasCompactSupport ⇑k) {Λ T : Finset Site}
    (h₁ : ∀ x c, load z b f x c ≠ 0 → x ∈ Λ) (h₂ : ∀ x c, load z b k x c ≠ 0 → x ∈ Λ)
    (h₃ : ∀ x ∈ T, load z b f x = 0) (h₄ : ∀ x ∈ T, load z b k x = 0) {s : ℝ} (hs : 0 < s) :
    let g := freeGraph betaChi_pos.le Λ
    let p := fun x : ↥Λ => load z b f x.val
    let q := fun x : ↥Λ => load z b k x.val
    error (XY.freeLaw betaChi Λ).toMeasure (information (T : Set Site))
        (expField hS z b f hf) (expField hS z b k hk) ≤
      s * cost g p q + 1/s * cost g p q * crossing g (observedSites Λ T) p q := by
  intro g p q
  have he := error_free Λ T (expField hS z b f hf) (expField hS z b k hk)
  dsimp only at he
  rw [expField_inside hS hf h₁,expField_inside hS hk h₂,
    integral_defect _ _ (fun x : ↥Λ => load z b f x.val) (fun x : ↥Λ => load z b k x.val)] at he
  refine he.trans_le ((div_le_iff₀' (vacuum_pos g 1)).mpr ?_)
  exact defect_average g (observedSites Λ T)
    (fun x hx => h₃ x.val ((mem_observedSites _ _ _).mp hx))
    (fun x hx => h₄ x.val ((mem_observedSites _ _ _).mp hx)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
