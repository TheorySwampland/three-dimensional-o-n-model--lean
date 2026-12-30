module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Definition
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! Integrate a uniformly bounded family on individual vectors. Compact
support makes the dependence on the scalar weight continuous even in
operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter MeasureTheory Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family of bounded operators continuous on individual vectors. -/
structure Integrand (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  value : Parameter → H →L[ℂ] H
  continuous : ∀ x, Continuous (fun z => value z x)
  bound : ℝ
  nonnegative : 0 ≤ bound
  uniform : ∀ z, ‖value z‖ ≤ bound

namespace Integrand

open Classical

variable (F : Integrand H) {K : Set Parameter} (hK : IsCompact K)

def extend (f : C(K,ℝ)) (z : Parameter) : ℝ := if h : z ∈ K then f ⟨z,h⟩ else 0

private theorem extend_at (f : C(K,ℝ)) {z : Parameter} (hz : z ∈ K) :
    extend f z = f ⟨z,hz⟩ := by rw [extend,dite_eq_left hz]

private theorem extend_continuous (f : C(K,ℝ)) : ContinuousOn (extend f) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun z => (extend_at f z.property).symm

include hK in
theorem integrable (f : C(K,ℝ)) (x : H) :
    Integrable (fun z => extend f z • F.value z x) (volume.restrict K) :=
  ((extend_continuous f).smul (F.continuous x).continuousOn).integrableOn_compact hK

variable [CompleteSpace H]

section Compact

variable [CompactSpace K]

include hK in
omit [CompleteSpace H] in
theorem estimate (f : C(K,ℝ)) (v : H) :
    ‖∫ z in K, extend f z • F.value z v‖ ≤ F.bound * volume.real K * ‖f‖ * ‖v‖ := by
  rw [show F.bound * volume.real K * ‖f‖ * ‖v‖ = ‖f‖ * (F.bound * ‖v‖) * volume.real K by ring]
  refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun z hz => ?_
  rw [norm_smul,extend_at f hz]
  exact mul_le_mul (f.norm_coe_le_norm _) ((F.value z).le_of_opNorm_le (F.uniform z) v)
    (norm_nonneg _) (norm_nonneg _)

def applyWeight (f : C(K,ℝ)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ z in K, extend f z • F.value z v
      map_add' := fun x y => by
        simp only [map_add,smul_add]
        exact integral_add (F.integrable hK f x) (F.integrable hK f y)
      map_smul' := fun c v => by
        simp only [map_smul,smul_comm _ c]
        exact integral_smul c _ }
    (F.bound * volume.real K * ‖f‖) (F.estimate hK f)

/-- Strong integration is a bounded real linear map on the continuous
weights of the fixed window. -/
def integrate : C(K,ℝ) →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := F.applyWeight hK
      map_add' := fun f g => by
        ext x
        change (∫ z in K, extend (f+g) z • F.value z x) =
          (∫ z in K, extend f z • F.value z x) + ∫ z in K, extend g z • F.value z x
        rw [← integral_add (F.integrable hK f x) (F.integrable hK g x)]
        refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
        simp only [extend_at _ hz,ContinuousMap.add_apply,add_smul]
      map_smul' := fun c f => by
        ext x
        change (∫ z in K, extend (c • f) z • F.value z x) =
          c • ∫ z in K, extend f z • F.value z x
        rw [← integral_smul]
        refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
        simp only [extend_at _ hz,ContinuousMap.smul_apply,smul_smul,smul_eq_mul] }
    (F.bound * volume.real K) fun f =>
      (F.applyWeight hK f).opNorm_le_bound
        (mul_nonneg (mul_nonneg F.nonnegative (measureReal_nonneg)) (norm_nonneg _))
        (F.estimate hK f)

omit [CompleteSpace H] in
theorem integrate_apply {f : C(K,ℝ)} {g : Parameter → ℝ}
    (he : ∀ z : K, f z = g z.val) (x : H) :
    F.integrate hK f x = ∫ z in K, g z • F.value z x := by
  change (∫ z in K, extend f z • F.value z x) = _
  refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
  rw [extend_at f hz,he]

end Compact

variable {f : Parameter → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)

def average : H →L[ℂ] H :=
  letI : CompactSpace (tsupport f) := isCompact_iff_compactSpace.mp hc.isCompact
  F.integrate hc.isCompact ⟨fun z => f z.val, hf.comp continuous_subtypeVal⟩

omit [CompleteSpace H] in
theorem average_apply (x : H) :
    F.average hf hc x = ∫ z, f z • F.value z x := by
  let : CompactSpace (tsupport f) := isCompact_iff_compactSpace.mp hc.isCompact
  refine (F.integrate_apply hc.isCompact (g := f) (f := ⟨_,hf.comp continuous_subtypeVal⟩)
    (fun _ => rfl) x).trans ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have h₀ : f z = 0 := by
    by_contra hn
    exact hz (subset_tsupport f hn)
  rw [h₀,zero_smul]

include hf hc in
omit [CompleteSpace H] in
theorem integrable_average (x : H) : Integrable fun z => f z • F.value z x :=
  (hf.smul (F.continuous x)).integrable_of_hasCompactSupport hc.smul_right

theorem average_mem {M : VonNeumannAlgebra H} (h : ∀ z, f z ≠ 0 → F.value z ∈ M) :
    F.average hf hc ∈ M := by
  rw [← M.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun T hT => ?_
  ext x
  change T (F.average hf hc x) = F.average hf hc (T x)
  rw [average_apply,average_apply,← T.integral_comp_comm (F.integrable_average hf hc x)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change T (f z • F.value z x) = f z • F.value z (T x)
  by_cases hz : f z = 0
  · rw [hz,zero_smul,zero_smul,map_zero]
  rw [T.map_smul_of_tower]
  exact congrArg (f z • ·) (DFunLike.congr_fun
    (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (h z hz)) x).symm

end Integrand

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
