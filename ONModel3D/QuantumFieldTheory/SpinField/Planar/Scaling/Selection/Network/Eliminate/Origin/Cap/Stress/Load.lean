module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Root
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The strain of a stream paired with a radial tensor and separate windows.
It is a bounded linear function of the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT Filter
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress (magneticExtension strain)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window
open Stress.Geometry (continuous_radius)
open Stress.Insertion.Radial (magnify continuous_magnify)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) {a : Block} {P : Potential} {r : Spacing}

/-- The windows read a radial vector placed at `x`. -/
def reading (Q : FieldLaw 2) (Δ : ℝ) (a : Block) (r : Spacing) (v : space Q Δ) (x : Point 2) : ℝ :=
  ∫ y : Config 2 a.n, mass a.f y *
    Stress.Multiple.Expansion.measure (magneticExtension (normalizedKernel Q)) Δ a.l r.val⁻¹ x y v

/-- The pairing with the strain. -/
def load (Q : FieldLaw 2) (Δ : ℝ) (a : Block) (P : Potential) (r : Spacing)
    (V : Fin 3 → Fin 3 → space Q Δ) : ℝ :=
  work P fun x i j => reading Q Δ a r (V i j) x

/-- The strain of the stream only acts at a distance from the windows. -/
structure Clear (a : Block) (P : Potential) (r : Spacing) : Prop where
  stream : ∀ i, HasCompactSupport ⇑(velocity P i)
  around : ∀ x i j, strain (velocity P) x i j ≠ 0 → Around a x r

include s in
theorem reading_measurable (v : space Q Δ) : AEStronglyMeasurable (reading Q Δ a r v) volume := by
  let q := r.val⁻¹
  have hv : Measurable (inversion : Point 2 → Point 2) := by
    unfold inversion
    exact ((continuous_radius.measurable.pow_const _).inv).smul measurable_id
  have hi : Measurable fun p : Point 2 × Config 2 a.n => inversion ∘ magnify q p :=
    Measurable.of_eval fun i => hv.comp ((measurable_pi_apply i).comp
      (continuous_magnify (n := a.n) q).measurable)
  have h₀ (i : Fin a.n) : Measurable fun p : Point 2 × Config 2 a.n =>
      radius (inversion (magnify q p i)) ^ (2*Δ) :=
    (continuous_radius.measurable.comp ((measurable_pi_apply i).comp hi)).pow_const _
  have h₃ : Measurable fun p : Point 2 × Config 2 a.n =>
      ∏ i, radius (inversion (magnify q p i)) ^ (2*Δ) := Finset.measurable_fun_prod _ fun i _ => h₀ i
  have h₁ : StronglyMeasurable fun p : Point 2 × Config 2 a.n =>
      Stress.Multiple.Expansion.outerState (magneticExtension (normalizedKernel Q)) Δ a.l (magnify q p) := by
    have h₄ := (state_measurable (K := normalizedKernel Q) s.geometry.conformal a.l).comp_measurable hi
    unfold Stress.Multiple.Expansion.outerState
    exact h₃.stronglyMeasurable.smul h₄
  have h₂ : StronglyMeasurable fun p : Point 2 × Config 2 a.n => mass a.f p.2 *
      Stress.Multiple.Expansion.measure (magneticExtension (normalizedKernel Q)) Δ a.l q p.1 p.2 v := by
    have hm : Continuous fun p : Point 2 × Config 2 a.n => mass a.f p.2 := by unfold mass; fun_prop
    have h₅ : StronglyMeasurable fun p : Point 2 × Config 2 a.n => ⟪q^((a.n:ℝ)*Δ+3) •
        Stress.Multiple.Expansion.outerState (magneticExtension (normalizedKernel Q)) Δ a.l (magnify q p),v⟫ :=
      (h₁.const_smul (q^((a.n:ℝ)*Δ+3))).inner stronglyMeasurable_const
    have h₆ := hm.stronglyMeasurable.mul h₅
    refine (congrArg StronglyMeasurable (funext fun p => ?_)).mp h₆
    change mass a.f p.2 * _ = _
    rw [Stress.Multiple.Expansion.measure,innerSL_apply_apply]
  exact h₂.integral_prod_right.aestronglyMeasurable

include s in
theorem reading_eq {x : Point 2} (h : Around a x r) (v : space Q Δ) :
    reading Q Δ a r v x = (r.val^3)⁻¹ * ⟪v,outer Q Δ a x r⟫ := by
  rw [outer_inner s h v,inv_mul_cancel_left₀ (pow_ne_zero 3 r.property.ne')]
  rfl

theorem reading_bound {x : Point 2} (h : Around a x r) (v : space Q Δ) :
    |reading Q Δ a r v x| ≤ (r.val^3)⁻¹ * (‖v‖ * ‖raw s.regular.products a‖) := by
  have hr : 0 < r.val := r.property
  rw [reading_eq s h,abs_mul,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (outer_norm s h) (norm_nonneg _))) (by positivity)

variable (h : Clear a P r)
include h

omit h in
/-- The total strain. -/
def cost (P : Potential) : ℝ := ∫ x, ∑ i, ∑ j, |strain (velocity P) x i j|

theorem strain_compact (i j : Fin 3) : HasCompactSupport fun x => strain (velocity P) x i j := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun i => (h.stream i).isCompact) fun x hx => ?_
  by_contra hn
  exact hx (strain_zero (fun i hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)) i j)

theorem strain_integrable (i j : Fin 3) : Integrable fun x => strain (velocity P) x i j :=
  (strain_continuous P i j).integrable_of_hasCompactSupport (strain_compact h i j)

theorem term_bound (v : space Q Δ) (x : Point 2) (i j : Fin 3) :
    |strain (velocity P) x i j * reading Q Δ a r v x| ≤
      |strain (velocity P) x i j| * ((r.val^3)⁻¹ * (‖v‖ * ‖raw s.regular.products a‖)) := by
  by_cases hx : strain (velocity P) x i j = 0
  · rw [hx,zero_mul,abs_zero,zero_mul]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (reading_bound s (h.around x i j hx) v) (abs_nonneg _)

include s in
theorem term_integrable (v : space Q Δ) (i j : Fin 3) :
    Integrable fun x => strain (velocity P) x i j * reading Q Δ a r v x := by
  refine ((strain_integrable h i j).abs.mul_const _).mono'
    ((strain_continuous P i j).aestronglyMeasurable.mul (reading_measurable s v))
    (.of_forall fun x => term_bound s h v x i j)

include s in
theorem load_eq (V : Fin 3 → Fin 3 → space Q Δ) : load Q Δ a P r V =
    ∑ i, ∑ j, ∫ x, strain (velocity P) x i j * reading Q Δ a r (V i j) x := by
  unfold load work
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => term_integrable s h (V i j) i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => term_integrable s h (V i j) i j

include s in
theorem load_add (V W : Fin 3 → Fin 3 → space Q Δ) :
    load Q Δ a P r (V + W) = load Q Δ a P r V + load Q Δ a P r W := by
  simp only [load_eq s h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (term_integrable s h (V i j) i j) (term_integrable s h (W i j) i j)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [Pi.add_apply]
  by_cases hx : strain (velocity P) x i j = 0
  · simp only [hx,zero_mul,add_zero]
  have h₀ := h.around x i j hx
  rw [reading_eq s h₀,reading_eq s h₀,reading_eq s h₀,inner_add_left]
  ring

include s in
theorem load_smul (c : ℝ) (V : Fin 3 → Fin 3 → space Q Δ) :
    load Q Δ a P r (c • V) = c * load Q Δ a P r V := by
  simp only [load_eq s h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [Pi.smul_apply]
  by_cases hx : strain (velocity P) x i j = 0
  · simp only [hx,zero_mul,mul_zero]
  have h₀ := h.around x i j hx
  rw [reading_eq s h₀,reading_eq s h₀,real_inner_smul_left]
  ring

theorem load_bound {V : Fin 3 → Fin 3 → space Q Δ} {B : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ B) :
    |load Q Δ a P r V| ≤ cost P * ((r.val^3)⁻¹ * (B * ‖raw s.regular.products a‖)) := by
  have hr : 0 < r.val := r.property
  unfold load work cost
  rw [← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun i _ => integrable_finsetSum _
    fun j _ => (strain_integrable h i j).abs).mul_const _) (.of_forall fun x => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (term_bound s h (V i j) x i j).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  gcongr
  exact hV i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
