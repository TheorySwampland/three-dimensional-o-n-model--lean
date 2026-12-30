module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order.Commute

/-! A real symmetric involution that maps multipliers to multipliers is a change of
sign times an involution that keeps the nonnegative functions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
  (cut cut_ae cut_adjoint)
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

local notation "L" => Lp ℂ 2 μ

/-- It suffices to test an operator on indicator functions. -/
theorem keeps_of_cut {T : L →L[ℂ] L} (h : ∀ s hs, T (cut μ s hs (one μ)) ∈ positive μ) : Keeps T := by
  have ha : Keeps T.adjoint := fun y hy => positive_of_cut fun s hs => by
    rw [T.adjoint_inner_right]
    exact inner_positive (h s hs) hy
  have := ha.adjoint
  rwa [ContinuousLinearMap.adjoint_adjoint] at this

/-- A kernel and its change of sign agree when both are nonnegative. -/
theorem Keeps.sign_eq {Q : L →L[ℂ] L} (hQ : Keeps Q) {s : Set X} {hs : MeasurableSet s}
    (h : Keeps (sign s hs * Q * sign s hs)) : Commute (sign s hs) Q ∧ sign s hs * Q * sign s hs = Q := by
  have hc := hQ.commute h
  obtain ⟨-, -, -, h₄⟩ := cut_split (μ := μ) s hs
  have he : sign (μ := μ) s hs = cut μ s hs + cut μ s hs - 1 := by
    rw [← h₄, sign]
    abel
  have hs' : Commute (sign s hs) Q := by
    rw [he]
    exact (hc.add_left hc).sub_left (.one_left Q)
  exact ⟨hs', by rw [hs'.eq, mul_assoc, sign_square, mul_one]⟩

theorem exists_sign {I : L →L[ℂ] L} (hI : I * I = 1) (ha : I.adjoint = I)
    (hr : ∀ᵐ z ∂μ, (I (one μ) z).im = 0)
    (hD : ∀ s hs t ht, Commute (I * cut μ s hs * I) (cut μ t ht)) :
    ∃ s hs, Keeps (sign s hs * I) ∧ Commute (sign s hs) I := by
  let g := I (one μ)
  let s : Set X := {z | 0 ≤ (g z).re}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (Complex.measurable_re.comp (Lp.stronglyMeasurable g).measurable)
  have hm (M N : L →L[ℂ] L) : (M * N).adjoint = N.adjoint * M.adjoint := ContinuousLinearMap.adjoint_comp M N
  have hg : sign s hs g ∈ positive μ := by
    filter_upwards [hr, cut_ae μ s hs g, cut_ae μ sᶜ hs.compl g,
      Lp.coeFn_sub (cut μ s hs g) (cut μ sᶜ hs.compl g)] with z h h₁ h₂ h₃
    have he : sign s hs g z = s.indicator (⇑g) z - sᶜ.indicator (⇑g) z := h₃.trans (by rw [Pi.sub_apply, h₁, h₂])
    rw [he]
    have h' : (g z).im = 0 := h
    by_cases hz : 0 ≤ (g z).re
    · have hz' : z ∈ s := hz
      simp [hz', h', hz]
    · have hz' : z ∉ s := hz
      simp [hz', h', (not_le.mp hz).le]
  have hR : Keeps (sign s hs * I) := by
    refine keeps_of_cut fun t ht => ?_
    have hp : (I * cut μ t ht * I).IsPositive := by
      have h := (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := L)).conj_adjoint (I * cut μ t ht)
      have he : (I * cut μ t ht).comp ((1 : L →L[ℂ] L).comp (I * cut μ t ht).adjoint) = I * cut μ t ht * I := by
        change I * cut μ t ht * (1 * (I * cut μ t ht).adjoint) = _
        rw [one_mul, hm, cut_adjoint, ha, ← mul_assoc, mul_assoc I, (cut_split t ht).1]
      rwa [he] at h
    have hk := keeps_of_commute hp fun u hu => hD t ht u hu
    have hc : Commute (I * cut μ t ht * I) (sign s hs) := (hD t ht s hs).sub_right (hD t ht sᶜ hs.compl)
    have he : (sign (μ := μ) s hs * I : L →L[ℂ] L) (cut μ t ht (one μ)) = (I * cut μ t ht * I) (sign s hs g) := by
      have h₁ : (I * cut μ t ht * I) (sign s hs g) = sign s hs ((I * cut μ t ht * I) g) :=
        DFunLike.congr_fun hc.eq g
      have h₂ : I g = one μ := DFunLike.congr_fun hI (one μ)
      rw [h₁]
      change _ = sign s hs (I (cut μ t ht (I g)))
      rw [h₂]
      rfl
    rw [he]
    exact hk _ hg
  refine ⟨s, hs, hR, ?_⟩
  have hR' : Keeps (I * sign s hs) := by
    have h := hR.adjoint
    rwa [hm, ha, sign_adjoint] at h
  have h₁ : sign s hs * (I * sign s hs) * sign s hs = sign s hs * I := by
    rw [mul_assoc, mul_assoc, sign_square, mul_one]
  have h₂ := (hR'.sign_eq (h₁ ▸ hR)).2
  rw [h₁] at h₂
  exact h₂

omit [IsFiniteMeasure μ] in
/-- If the sign commutes with a second operator, its conjugate keeps the cone. -/
theorem Keeps.conjugate {I p : L →L[ℂ] L} {s : Set X} {hs : MeasurableSet s} (hR : Keeps (sign s hs * I))
    (hc : Commute (sign s hs) I) (hp : Keeps p) (hsp : Commute (sign s hs) p) : Keeps (I * p * I) := by
  have he : (sign s hs * I) * p * (sign s hs * I) = I * p * I := by
    calc
      _ = I * sign s hs * p * (sign s hs * I) := by rw [hc.eq]
      _ = I * (sign s hs * p) * (sign s hs * I) := by rw [mul_assoc I]
      _ = I * (p * sign s hs) * (sign s hs * I) := by rw [hsp.eq]
      _ = I * p * (sign s hs * sign s hs) * I := by simp only [mul_assoc]
      _ = _ := by rw [sign_square, mul_one]
  rw [← he]
  exact (hR.mul hp).mul hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
