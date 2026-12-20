module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment
import Mathlib.Tactic.LinearCombination

/-! Change from the field axis to an oblique orthonormal pair. The
change of coordinates is an involution, so the inverse in the transformed
field weight uses the same two coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation (fieldLaw total)
open Critical.Charge (axisSum integral_torusLaw_rotate)

variable {N : ℕ+} {x y : Fin N} {c d : ℝ}

def obliqueLinear (x y : Fin N) (c d : ℝ) : SpinSpace N →ₗ[ℝ] SpinSpace N where
  toFun s := WithLp.toLp 2 fun k =>
    if k = x then c * s x + d * s y else if k = y then d * s x - c * s y else s k
  map_add' s t := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' a s := by
    ext k
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

theorem norm_obliqueLinear (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (s : SpinSpace N) :
    ‖obliqueLinear x y c d s‖ = ‖s‖ := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ y⟩
  have he (v : SpinSpace N) :
      ‖v‖^2 = (v x)^2 + (v y)^2 + ∑ k ∈ (Finset.univ.erase x).erase y, (v k)^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),← Finset.sum_erase_add _ _ hy]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he,he s]
  congr 1
  · simp only [obliqueLinear,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,ite_true,
      ite_eq_right hxy.symm]
    linear_combination ((s x)^2 + (s y)^2) * hcd
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hky,hk'⟩ := Finset.mem_erase.mp hk
    simp [obliqueLinear,hky,(Finset.mem_erase.mp hk').1]

def oblique (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  let L : SpinSpace N →ₗᵢ[ℝ] SpinSpace N :=
    ⟨obliqueLinear x y c d,norm_obliqueLinear hxy hcd⟩
  L.toLinearIsometryEquiv rfl

theorem oblique_first (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (s : SpinSpace N) :
    oblique hxy hcd s x = c * s x + d * s y := by
  change obliqueLinear x y c d s x = _
  simp [obliqueLinear]

theorem oblique_second (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (s : SpinSpace N) :
    oblique hxy hcd s y = d * s x - c * s y := by
  change obliqueLinear x y c d s y = _
  simp [obliqueLinear,hxy.symm]

theorem oblique_other (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) {k : Fin N}
    (hkx : k ≠ x) (hky : k ≠ y) (s : SpinSpace N) : oblique hxy hcd s k = s k := by
  change obliqueLinear x y c d s k = _
  simp [obliqueLinear,hkx,hky]

theorem oblique_involutive (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) :
    Function.Involutive (oblique hxy hcd) := by
  intro s
  ext k
  by_cases hkx : k = x
  · subst k
    rw [oblique_first,oblique_first,oblique_second]
    linear_combination s x * hcd
  by_cases hky : k = y
  · subst k
    rw [oblique_second,oblique_first,oblique_second]
    linear_combination s y * hcd
  rw [oblique_other hxy hcd hkx hky,oblique_other hxy hcd hkx hky]

variable {T : Type} [AddCommGroup T] [Fintype T]

private theorem map_tilted_rotate (β : ℝ) (π : Site →+ T)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (G : (T → Spin N) → ℝ) :
    ((torusLaw N β π).toMeasure.tilted (fun η => G (fun a => rotateSpin U (η a)))).map
      (fun η a => rotateSpin U (η a)) = (torusLaw N β π).toMeasure.tilted G := by
  let R : (T → Spin N) → (T → Spin N) := fun η a => rotateSpin U (η a)
  have hm : Measurable R :=
    (continuous_pi fun a => (rotateSpin U).continuous.comp (continuous_apply a)).measurable
  have hz := integral_torusLaw_rotate β π U (fun η => Real.exp (G η))
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm hS,tilted_apply_eq_ofReal_integral' _ (hm hS),
    tilted_apply_eq_ofReal_integral' _ hS,hz,← integral_indicator (hm hS),← integral_indicator hS]
  apply congrArg ENNReal.ofReal
  refine Eq.trans ?_ (integral_torusLaw_rotate β π U _)
  apply integral_congr_ae
  filter_upwards with η
  by_cases ha : R η ∈ S
  · rw [Set.indicator_of_mem (show η ∈ R ⁻¹' S from ha),Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem (show η ∉ R ⁻¹' S from ha),Set.indicator_of_notMem ha]

theorem map_fieldLaw_oblique (β : ℝ) (π : Site →+ T) (H : ℝ) (hxy : x ≠ y)
    (hcd : c^2 + d^2 = 1) :
    (fieldLaw β π x H).toMeasure.map (fun η a => rotateSpin (oblique hxy hcd) (η a)) =
      (torusLaw N β π).toMeasure.tilted
        (fun η => axisSum x (fun _ => H*c) η + axisSum y (fun _ => H*d) η) := by
  let G (η : T → Spin N) := axisSum x (fun _ => H*c) η + axisSum y (fun _ => H*d) η
  let R (η : T → Spin N) (a : T) := rotateSpin (oblique hxy hcd) (η a)
  have he (η : T → Spin N) : G η = H * total x (R η) := by
    rw [total,Finset.mul_sum]
    unfold G axisSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change H*c*(η a).val x + H*d*(η a).val y = H * oblique hxy hcd (η a).val x
    rw [oblique_first]
    ring
  have hR (η : T → Spin N) : R (R η) = η :=
    funext fun a => Subtype.ext (oblique_involutive hxy hcd (η a).val)
  have ht : (fun η => G (R η)) = (fun η => H * total x η) := by
    funext η
    rw [he,hR]
  have h := map_tilted_rotate β π (oblique hxy hcd) G
  change ((torusLaw N β π).toMeasure.tilted (fun η => G (R η))).map R = _ at h
  rw [ht] at h
  exact h

theorem measurePreserving_fieldLaw_oblique (β : ℝ) (π : Site →+ T) (H : ℝ) (hxy : x ≠ y)
    (hcd : c^2 + d^2 = 1) :
    MeasurePreserving (fun η a => rotateSpin (oblique hxy hcd) (η a))
      (fieldLaw β π x H).toMeasure ((torusLaw N β π).toMeasure.tilted
        (fun η => axisSum x (fun _ => H*c) η + axisSum y (fun _ => H*d) η)) :=
  ⟨(continuous_pi fun a => (rotateSpin _).continuous.comp (continuous_apply a)).measurable,
    map_fieldLaw_oblique β π H hxy hcd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
