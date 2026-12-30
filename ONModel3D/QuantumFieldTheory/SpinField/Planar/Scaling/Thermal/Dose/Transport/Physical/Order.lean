module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Density.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Local
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith

/-! Operators on complex L² that keep the nonnegative functions. The cone is
self-dual. A change of sign that turns one such operator into another one
commutes with it, and a positive operator commuting with all restrictions
keeps the cone. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
  (positive positive_smul positive_closed)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
  (cut cut_ae cut_adjoint cut_mul multiplier multiplier_ae commute_local)
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "L" => Lp ℂ 2 μ

/-- The operator maps nonnegative functions to nonnegative functions. -/
@[expose] def Keeps (T : L →L[ℂ] L) : Prop := ∀ x ∈ positive μ, T x ∈ positive μ

theorem Keeps.mul {S T : L →L[ℂ] L} (hS : Keeps S) (hT : Keeps T) : Keeps (S * T) :=
  fun x hx => hS _ (hT x hx)

theorem positive_add {x y : L} (hx : x ∈ positive μ) (hy : y ∈ positive μ) : x + y ∈ positive μ := by
  filter_upwards [hx, hy, Lp.coeFn_add x y] with z h₁ h₂ h
  rw [h, Pi.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨add_nonneg h₁.1 h₂.1, by rw [h₁.2, h₂.2, add_zero]⟩

theorem positive_zero : (0 : L) ∈ positive μ := by
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with z hz
  rw [hz]
  exact ⟨le_rfl, rfl⟩

theorem zero_of_both {x : L} (hx : x ∈ positive μ) (hn : -x ∈ positive μ) : x = 0 := by
  apply Lp.ext
  filter_upwards [hx, hn, Lp.coeFn_neg x, Lp.coeFn_zero ℂ 2 μ] with z h₁ h₂ h h₀
  rw [h, Pi.neg_apply, Complex.neg_re] at h₂
  rw [h₀]
  exact Complex.ext (le_antisymm (neg_nonneg.mp h₂.1) h₁.1) h₁.2

theorem cut_positive (s : Set X) (hs : MeasurableSet s) : Keeps (cut μ s hs) := by
  intro x hx
  filter_upwards [hx, cut_ae μ s hs x] with z hz h
  rw [h]
  by_cases hm : z ∈ s
  · rwa [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm]
    exact ⟨le_rfl, rfl⟩

theorem inner_positive {x y : L} (hx : x ∈ positive μ) (hy : y ∈ positive μ) :
    0 ≤ (⟪x, y⟫_ℂ).re ∧ (⟪x, y⟫_ℂ).im = 0 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) x y
  have hp : ∀ᵐ z ∂μ, 0 ≤ (⟪x z, y z⟫_ℂ).re ∧ (⟪x z, y z⟫_ℂ).im = 0 := by
    filter_upwards [hx, hy] with z h₁ h₂
    rw [RCLike.inner_apply']
    change 0 ≤ (star (x z) * y z).re ∧ (star (x z) * y z).im = 0
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      h₁.2, h₂.2]
    simpa using mul_nonneg h₁.1 h₂.1
  rw [L2.inner_def]
  constructor
  · exact (integral_nonneg_of_ae (hp.mono fun _ h => h.1)).trans_eq (integral_re hi)
  · exact (integral_im hi).symm.trans (integral_eq_zero_of_ae (hp.mono fun _ h => h.2))

theorem inner_cut (s : Set X) (hs : MeasurableSet s) (x y : L) :
    ⟪cut μ s hs x, y⟫_ℂ = ∫ z in s, ⟪x z, y z⟫_ℂ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cut_ae μ s hs x] with z hz
  rw [hz]
  by_cases h : z ∈ s <;> simp [h]

variable [IsFiniteMeasure μ]

variable (μ) in
/-- The constant function one. -/
@[expose] def one : L := Lp.const 2 μ 1

theorem one_ae : ⇑(one μ) =ᵐ[μ] fun _ => 1 := Lp.coeFn_const 2 μ (1 : ℂ)

theorem one_positive : one μ ∈ positive μ := by
  filter_upwards [one_ae (μ := μ)] with z hz
  rw [hz]
  exact ⟨zero_le_one, rfl⟩

/-- Pairings with indicator functions detect the cone. -/
theorem positive_of_cut {x : L} (h : ∀ s hs, 0 ≤ (⟪cut μ s hs (one μ), x⟫_ℂ).re ∧
    (⟪cut μ s hs (one μ), x⟫_ℂ).im = 0) : x ∈ positive μ := by
  have hx : Integrable (⇑x) μ := (Lp.memLp x).integrable one_le_two
  have hs (s : Set X) (hs : MeasurableSet s) : ⟪cut μ s hs (one μ), x⟫_ℂ = ∫ z in s, x z ∂μ := by
    rw [inner_cut]
    refine setIntegral_congr_ae hs ((one_ae (μ := μ)).mono fun z hz _ => ?_)
    rw [hz, RCLike.inner_apply']
    simp
  have hr : ∀ᵐ z ∂μ, 0 ≤ (x z).re :=
    ae_nonneg_of_forall_setIntegral_nonneg hx.re fun s ms _ => by
      change 0 ≤ ∫ z in s, RCLike.re (x z) ∂μ
      rw [integral_re hx.integrableOn, ← hs s ms]
      exact (h s ms).1
  have hm : (fun z => (x z).im) =ᵐ[μ] 0 :=
    hx.im.ae_eq_zero_of_forall_setIntegral_eq_zero fun s ms _ => by
      rw [integral_im hx.integrableOn, ← hs s ms]
      exact (h s ms).2
  filter_upwards [hr, hm] with z h₁ h₂ using ⟨h₁, h₂⟩

/-- The cone of nonnegative functions is self-dual. -/
theorem positive_dual {x : L} : x ∈ positive μ ↔
    ∀ y ∈ positive μ, 0 ≤ (⟪y, x⟫_ℂ).re ∧ (⟪y, x⟫_ℂ).im = 0 :=
  ⟨fun hx _ hy => inner_positive hy hx,
    fun h => positive_of_cut fun s hs => h _ (cut_positive s hs _ one_positive)⟩

theorem Keeps.adjoint {T : L →L[ℂ] L} (h : Keeps T) : Keeps T.adjoint := fun x hx =>
  positive_dual.mpr fun y hy => by
    rw [T.adjoint_inner_right]
    exact inner_positive (h y hy) hx

/-- The nonnegative functions span the whole space. -/
theorem zero_of_positive {T : L →L[ℂ] L} (h : ∀ x ∈ positive μ, T x = 0) : T = 0 := by
  have ha (y : L) : T.adjoint y = 0 := by
    refine zero_of_both (positive_dual.mpr fun x hx => ?_) (positive_dual.mpr fun x hx => ?_)
    · rw [T.adjoint_inner_right, h x hx, inner_zero_left]
      exact ⟨le_rfl, rfl⟩
    · rw [inner_neg_right, T.adjoint_inner_right, h x hx, inner_zero_left, neg_zero]
      exact ⟨le_rfl, rfl⟩
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  rw [← T.adjoint_inner_right, ha, inner_zero_right, zero_apply, inner_zero_left]

theorem ext_positive {S T : L →L[ℂ] L} (h : ∀ x ∈ positive μ, S x = T x) : S = T :=
  sub_eq_zero.mp (zero_of_positive fun x hx => by rw [sub_apply, h x hx, sub_self])

/-- The change of sign outside a set. -/
@[expose] def sign (s : Set X) (hs : MeasurableSet s) : L →L[ℂ] L := cut μ s hs - cut μ sᶜ hs.compl

omit [IsFiniteMeasure μ] in
theorem cut_split (s : Set X) (hs : MeasurableSet s) :
    cut μ s hs * cut μ s hs = cut μ s hs ∧ cut μ sᶜ hs.compl * cut μ s hs = 0 ∧
      cut μ s hs * cut μ sᶜ hs.compl = 0 ∧ cut μ s hs + cut μ sᶜ hs.compl = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousLinearMap.ext fun x => Lp.ext ?_
  · filter_upwards [cut_ae μ s hs x, cut_ae μ s hs (cut μ s hs x)] with z h₁ h₂
    rw [mul_apply_eq_comp, h₂]
    by_cases h : z ∈ s <;> simp [h, h₁]
  · filter_upwards [cut_ae μ s hs x, cut_ae μ sᶜ hs.compl (cut μ s hs x), Lp.coeFn_zero ℂ 2 μ] with z h₁ h₂ h₀
    rw [mul_apply_eq_comp, h₂, zero_apply, h₀]
    by_cases h : z ∈ s <;> simp [h, h₁]
  · filter_upwards [cut_ae μ sᶜ hs.compl x, cut_ae μ s hs (cut μ sᶜ hs.compl x), Lp.coeFn_zero ℂ 2 μ] with z h₁ h₂ h₀
    rw [mul_apply_eq_comp, h₂, zero_apply, h₀]
    by_cases h : z ∈ s <;> simp [h, h₁]
  · filter_upwards [cut_ae μ sᶜ hs.compl x, cut_ae μ s hs x,
      Lp.coeFn_add (cut μ s hs x) (cut μ sᶜ hs.compl x)] with z h₁ h₂ h₀
    rw [add_apply, h₀, Pi.add_apply, h₁, h₂]
    by_cases h : z ∈ s <;> simp [h]

omit [IsFiniteMeasure μ] in
theorem sign_square (s : Set X) (hs : MeasurableSet s) : sign (μ := μ) s hs * sign s hs = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cut_split (μ := μ) s hs
  obtain ⟨h₅, -⟩ := cut_split (μ := μ) sᶜ hs.compl
  rw [sign, sub_mul, mul_sub, mul_sub, h₁, h₂, h₃, h₅, sub_zero, zero_sub, sub_neg_eq_add, h₄]

omit [IsFiniteMeasure μ] in
theorem sign_adjoint (s : Set X) (hs : MeasurableSet s) : (sign (μ := μ) s hs).adjoint = sign s hs := by
  rw [sign, map_sub, cut_adjoint, cut_adjoint]

omit [IsFiniteMeasure μ] in
theorem sign_cut (s : Set X) (hs : MeasurableSet s) :
    sign s hs * cut μ s hs = cut μ s hs ∧ cut μ s hs * sign s hs = cut μ s hs ∧
      sign s hs * cut μ sᶜ hs.compl = -cut μ sᶜ hs.compl ∧
      cut μ sᶜ hs.compl * sign s hs = -cut μ sᶜ hs.compl := by
  obtain ⟨h₁, h₂, h₃, -⟩ := cut_split (μ := μ) s hs
  obtain ⟨h₅, -⟩ := cut_split (μ := μ) sᶜ hs.compl
  simp only [sign, sub_mul, mul_sub, h₁, h₂, h₃, h₅, sub_zero, zero_sub, and_self]

/-- Two operators keeping the cone that differ by a change of sign commute with it. -/
theorem Keeps.commute {Q : L →L[ℂ] L} (hQ : Keeps Q) {s : Set X} {hs : MeasurableSet s}
    (h : Keeps (sign s hs * Q * sign s hs)) : Commute (cut μ s hs) Q := by
  obtain ⟨-, -, -, h₄⟩ := cut_split (μ := μ) s hs
  obtain ⟨h₁, h₂, h₃, h₅⟩ := sign_cut (μ := μ) s hs
  have hl : cut μ sᶜ hs.compl * Q * cut μ s hs = 0 := by
    refine zero_of_positive fun x hx => ?_
    have hy := cut_positive s hs x hx
    refine zero_of_both (cut_positive _ _ _ (hQ _ hy)) ?_
    have hz := cut_positive sᶜ hs.compl _ (h _ hy)
    have e₁ : sign s hs (cut μ s hs x) = cut μ s hs x := DFunLike.congr_fun h₁ x
    have e₂ (v : L) : cut μ sᶜ hs.compl (sign s hs v) = -cut μ sᶜ hs.compl v := DFunLike.congr_fun h₅ v
    change cut μ sᶜ hs.compl (sign s hs (Q (sign s hs (cut μ s hs x)))) ∈ _ at hz
    rwa [e₁, e₂] at hz
  have hr : cut μ s hs * Q * cut μ sᶜ hs.compl = 0 := by
    refine zero_of_positive fun x hx => ?_
    have hy := cut_positive sᶜ hs.compl x hx
    refine zero_of_both (cut_positive _ _ _ (hQ _ hy)) ?_
    have hz := cut_positive s hs _ (h _ hy)
    have e₁ : sign s hs (cut μ sᶜ hs.compl x) = -cut μ sᶜ hs.compl x := DFunLike.congr_fun h₃ x
    have e₂ (v : L) : cut μ s hs (sign s hs v) = cut μ s hs v := DFunLike.congr_fun h₂ v
    change cut μ s hs (sign s hs (Q (sign s hs (cut μ sᶜ hs.compl x)))) ∈ _ at hz
    rwa [e₁, e₂, map_neg, map_neg] at hz
  change cut μ s hs * Q = Q * cut μ s hs
  calc
    cut μ s hs * Q = cut μ s hs * Q * (cut μ s hs + cut μ sᶜ hs.compl) := by rw [h₄, mul_one]
    _ = (cut μ s hs + cut μ sᶜ hs.compl) * Q * cut μ s hs := by
      rw [mul_add, hr, add_zero, add_mul, add_mul, hl, add_zero]
    _ = Q * cut μ s hs := by rw [h₄, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
