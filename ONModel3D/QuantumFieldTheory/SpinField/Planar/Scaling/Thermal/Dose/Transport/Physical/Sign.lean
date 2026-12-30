module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Polar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order.Commute

/-! A symmetric involution that commutes with all restrictions is a change of sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product (cut cut_adjoint)
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

local notation "L" => Lp ℂ 2 μ

/-- An operator that vanishes on indicator functions vanishes. -/
theorem zero_of_cut {T : L →L[ℂ] L} (h : ∀ s hs, T (cut μ s hs (one μ)) = 0) : T = 0 := by
  have ha (y : L) : T.adjoint y = 0 := by
    refine zero_of_both (positive_of_cut fun s hs => ?_) (positive_of_cut fun s hs => ?_)
    · rw [T.adjoint_inner_right, h, inner_zero_left]
      exact ⟨le_rfl, rfl⟩
    · rw [inner_neg_right, T.adjoint_inner_right, h, inner_zero_left, neg_zero]
      exact ⟨le_rfl, rfl⟩
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  rw [← T.adjoint_inner_right, ha, inner_zero_right, zero_apply, inner_zero_left]

private theorem keeps_one {R : L →L[ℂ] L} (hR : R * R = 1) (ha : R.adjoint = R) (hk : Keeps R)
    (hc : ∀ s hs, Commute R (cut μ s hs)) : R = 1 := by
  let q : L →L[ℂ] L := 1 - R
  have hq : q.adjoint = q := by rw [map_sub, ha]; congr 1; exact star_one _
  have hs : q * q = q + q := by
    change (1 - R) * (1 - R) = 1 - R + (1 - R)
    rw [sub_mul, mul_sub, mul_sub, hR, one_mul, mul_one, one_mul]
    abel
  have hp : (q * q).IsPositive := by
    have h := ContinuousLinearMap.isPositive_self_comp_adjoint q
    rwa [hq] at h
  have hqc : ∀ s hs, Commute q (cut μ s hs) := fun s hs => (Commute.one_left _).sub_left (hc s hs)
  have hk' := keeps_of_commute hp fun s hs => (hqc s hs).mul_left (hqc s hs)
  have h₀ : (q * q) (one μ) = 0 := by
    refine zero_of_both (hk' _ one_positive) ?_
    have h₁ : R * (q * q) = -(q * q) := by
      rw [hs]
      change R * (1 - R + (1 - R)) = -(1 - R + (1 - R))
      rw [mul_add, mul_sub, hR, mul_one]
      abel
    have h₂ := hk _ (hk' _ one_positive)
    change (R * (q * q)) (one μ) ∈ _ at h₂
    rwa [h₁] at h₂
  have h₂ : q = 0 := zero_of_cut fun s ms => by
    have h₃ : q (one μ) = 0 := by
      rw [hs] at h₀
      change q (one μ) + q (one μ) = 0 at h₀
      have h₄ : (2 : ℂ) • q (one μ) = 0 := by rw [two_smul]; exact h₀
      exact (smul_eq_zero.mp h₄).resolve_left two_ne_zero
    rw [show q (cut μ s ms (one μ)) = cut μ s ms (q (one μ)) from DFunLike.congr_fun (hqc s ms).eq (one μ), h₃,
      map_zero]
  exact (sub_eq_zero.mp h₂).symm

omit [IsFiniteMeasure μ] in
theorem cut_commute (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (cut μ s hs) (cut μ t ht) := by
  change _ * _ = _ * _
  rw [Planar.Recovery.Plane.Arm.Product.cut_mul, Planar.Recovery.Plane.Arm.Product.cut_mul]
  congr 1
  exact Set.inter_comm _ _

/-- Real pairings with all indicator functions give a real function. -/
theorem real_of_cut {x : L} (h : ∀ s hs, (⟪cut μ s hs (one μ), x⟫_ℂ).im = 0) : ∀ᵐ z ∂μ, (x z).im = 0 := by
  have hi : Integrable (⇑x) μ := (Lp.memLp _).integrable one_le_two
  refine hi.im.ae_eq_zero_of_forall_setIntegral_eq_zero fun s ms _ => ?_
  rw [integral_im hi.integrableOn]
  have h₁ : ⟪cut μ s ms (one μ), x⟫_ℂ = ∫ z in s, x z ∂μ := by
    rw [inner_cut]
    refine setIntegral_congr_ae ms ((one_ae (μ := μ)).mono fun z hz _ => ?_)
    rw [hz, RCLike.inner_apply']
    simp
  rw [← h₁]
  exact h s ms

theorem sign_of_commute {u : L →L[ℂ] L} (hu : u * u = 1) (ha : u.adjoint = u)
    (hc : ∀ s hs, Commute u (cut μ s hs)) : ∃ s hs, u = sign s hs := by
  have hr : ∀ᵐ z ∂μ, (u (one μ) z).im = 0 := by
    refine real_of_cut fun s ms => ?_
    have h₂ : ⟪cut μ s ms (one μ), u (one μ)⟫_ℂ = ⟪u (cut μ s ms (one μ)), cut μ s ms (one μ)⟫_ℂ := by
      have e : cut μ s ms (cut μ s ms (one μ)) = cut μ s ms (one μ) :=
        DFunLike.congr_fun (cut_split (μ := μ) s ms).1 (one μ)
      have c : u (cut μ s ms (one μ)) = cut μ s ms (u (one μ)) := DFunLike.congr_fun (hc s ms).eq (one μ)
      rw [← u.adjoint_inner_right, ha, c, ← cut_adjoint μ s ms, (cut μ s ms).adjoint_inner_right, cut_adjoint, e]
    refine Complex.conj_eq_iff_im.mp ?_
    rw [h₂, inner_conj_symm, ← u.adjoint_inner_right, ha]
  obtain ⟨s, hs, hk, hs'⟩ := exists_sign hu ha hr fun s hs t ht => by
    rw [(hc s hs).eq, mul_assoc, hu, mul_one]
    exact cut_commute s t hs ht
  have h := keeps_one (R := sign s hs * u) (by
    rw [mul_assoc, ← mul_assoc u, ← hs'.eq, mul_assoc, hu, mul_one, sign_square]) (by
    have e : (sign s hs * u).adjoint = u.adjoint * (sign s hs).adjoint := ContinuousLinearMap.adjoint_comp _ _
    rw [e, ha, sign_adjoint, hs'.eq]) hk fun t ht =>
      ((cut_commute s t hs ht).sub_left (cut_commute sᶜ t hs.compl ht)).mul_left (hc t ht)
  exact ⟨s, hs, by rw [← mul_one (sign s hs), ← h, ← mul_assoc, sign_square, one_mul]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
