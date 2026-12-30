module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Field
import Mathlib.Analysis.Normed.Group.Bounded

/-! The charge density varies continuously with the magnetic configuration
and the integration variable. At a collision the weight is locally constant,
so on a compact family of configurations there is one integrable majorant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux Stress.WardFlux.Single
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {y : Config 2 n}
    {g : Point 2 → ℝ} {c : Fin n → ℝ} {Y : Set (Config 2 n)}

theorem density_continuous (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hs : ContDiff ℝ ∞ g) (he : ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i)
    (x : Point 2) :
    ContinuousAt (fun v : Config 2 n × Point 2 => density G l g v.1 v.2) (y,x) := by
  by_cases hx : x ∈ range y
  · obtain ⟨j,rfl⟩ := hx
    have hv : ContinuousAt (fun _ : Config 2 n × Point 2 => (0:ℝ)) (y,y j) := continuousAt_const
    refine hv.congr_of_eventuallyEq ?_
    have ht : Tendsto Prod.snd (𝓝 (y,y j)) (𝓝 (y j)) := continuousAt_snd
    filter_upwards [ht.eventually (he j).eventuallyEq_nhds] with v h
    simp [density,h.fderiv_eq]
  have hm : Continuous fun v : Config 2 n × Point 2 => (Fin.cons v.2 v.1 : Config 2 (n+1)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact continuous_snd
    | succ j => exact (continuous_apply j).comp continuous_fst
  have hi := Fin.cons_injective_iff.mpr ⟨hx,hy⟩
  have hj (i : Fin 3) :
      ContinuousAt (fun v : Config 2 n × Point 2 => entry G l v.1 i 0 v.2) (y,x) :=
    ((hg.smooth _ (Fin.cons (.inr (Matrix.single i 0 1)) (.inl ∘ l))).contDiffAt
      ((Stress.Fixed.Construction.isOpen_injective_config _).mem_nhds hi)).continuousAt.comp
        (x := (y,x)) hm.continuousAt
  unfold ContinuousAt density
  refine tendsto_finsetSum _ fun i _ => (hj i).tendsto.mul ?_
  exact (((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Pi.single i 1))).comp
    continuous_snd).tendsto (y,x)

private theorem remainder {H Z : Point 2 → ℝ} (hH : Integrable H) (hZ : Integrable Z)
    (hb : ∀ x, |H x| ≤ Z x) {A : Set (Point 2)} (hA : MeasurableSet A) :
    dist (∫ x, H x) (∫ x in A, H x) ≤ (∫ x, Z x) - ∫ x in A, Z x := by
  rw [Real.dist_eq,← integral_add_compl hA hH,add_sub_cancel_left,
    ← integral_add_compl hA hZ,add_sub_cancel_left]
  exact abs_integral_le_integral_abs.trans (integral_mono hH.abs.integrableOn hZ.integrableOn hb)

theorem uniform_exhaust_of_le (hg : Fields G) (l : Fin n → Fin 2) (hY : IsCompact Y)
    (hy : ∀ y ∈ Y, Function.Injective y) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ y ∈ Y, ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i)
    {R : ℝ} (small : ∀ x ∈ tsupport g, ∀ k, |x k| < R)
    {F : Config 2 n → Point 2 → ℝ} (hi : ∀ y ∈ Y, Integrable (F y))
    (hle : ∀ y ∈ Y, ∀ x, |F y x| ≤ |density G l g y x|) :
    TendstoUniformlyOn (fun s y => ∫ x in slab R (-R) (-s) ∪ slab R s R, F y x)
      (fun y => ∫ x, F y x) (𝓝[>] 0) Y := by
  have hcont : ContinuousOn (fun v : Config 2 n × Point 2 => density G l g v.1 v.2)
      (Y ×ˢ tsupport g) :=
    fun v hv => (density_continuous hg l (hy _ hv.1) hs (he _ hv.1) v.2).continuousWithinAt
  obtain ⟨M,hM⟩ := (hY.prod hc.isCompact).exists_bound_of_continuousOn hcont
  let Z := (tsupport g).indicator fun _ => M
  have hZ : Integrable Z :=
    (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
      (integrableOn_const hc.isCompact.measure_ne_top)
  have hb (y) (h : y ∈ Y) (x) : |density G l g y x| ≤ Z x := by
    unfold Z
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx]
      exact hM (y,x) ⟨h,hx⟩
    rw [indicator_of_notMem hx,density_zero G l y hx,abs_zero]
  have hz (x) (hx : Z x ≠ 0) : ∀ k, |x k| < R := by
    apply small
    by_contra h
    exact hx (indicator_of_notMem h _)
  have ht := (exhaust hz hZ).const_sub (∫ x, Z x)
  rw [sub_self] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with s h y hy'
  exact (remainder (hi y hy') hZ (fun x => (hle y hy' x).trans (hb y hy' x))
    (measurableSet_Icc.union measurableSet_Icc)).trans_lt h

theorem uniform_exhaust (hg : Fields G) (l : Fin n → Fin 2) (hY : IsCompact Y)
    (hy : ∀ y ∈ Y, Function.Injective y) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ y ∈ Y, ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i)
    {R : ℝ} (small : ∀ x ∈ tsupport g, ∀ k, |x k| < R) :
    TendstoUniformlyOn (fun s y => ∫ x in slab R (-R) (-s) ∪ slab R s R, density G l g y x)
      (fun y => ∫ x, density G l g y x) (𝓝[>] 0) Y := by
  exact uniform_exhaust_of_le hg l hY hy hs hc he small
    (fun y h => weight_integrable hg l (hy y h) hs hc (he y h)) (fun _ _ _ => le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
