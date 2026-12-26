module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Cap
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
import Mathlib.Tactic

/-! An atomless single-spin direction prevents a vanishing stationary layer mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

theorem singleton_zero (hN : 2 ≤ N.val) (x : Spin N) : sphereLaw N {x} = 0 := by
  have hi : Invariant (sphereLaw N) (fun u => u.val) :=
    fun g => ⟨Frame.act g, Frame.act_preserving g, Frame.act_val g⟩
  have hn : N.val - 1 ≠ 0 := by omega
  have hs : Tendsto (fun t : ℝ => 2^N.val / (1 : ℝ)^(N.val - 1) * t^(N.val - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [hn] using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).pow (N.val - 1)).const_mul ((2:ℝ)^N.val)
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (ge_of_tendsto hs ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (measureReal_mono ?_).trans
    (hi.cap measurable_subtypeVal one_pos x.val (show 0 < t from ht))
  intro y hy
  have he : y = x := hy
  subst y
  exact ⟨(norm_eq_of_mem_sphere x).ge, by simpa using (show 0 < t from ht).le⟩

theorem mean_update_injective (s : Layer N L) (i : Square L) :
    Function.Injective (fun x => layerMean (Function.update s i x)) := by
  classical
  have hL : 0 < (L.val:ℝ) := by exact_mod_cast L.pos
  have he (x : Spin N) : layerMean (Function.update s i x) =
      ((L.val:ℝ)^2)⁻¹ • (x.val + ∑ j ∈ Finset.univ.erase i, (s j).val) := by
    rw [layerMean, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (congrArg (x.val + ·) (Finset.sum_congr rfl
      fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]))
  intro x y h
  simp only [he, smul_right_inj (by positivity : ((L.val:ℝ)^2)⁻¹ ≠ 0), add_left_inj] at h
  exact Subtype.ext h

theorem mean_zero_null (hN : 2 ≤ N.val) (L : ℕ+) :
    Vacuum.law N L {s | layerMean s = 0} = 0 := by
  let i : Square L := 0
  let h := Stiffness.Mark.measurePreserving_update (sphereLaw N) i
  have hm : MeasurableSet {s : Layer N L | layerMean s = 0} :=
    measurableSet_eq_fun continuous_mean.measurable measurable_const
  rw [← h.measure_preimage hm.nullMeasurableSet, Measure.prod_apply (h.measurable hm)]
  have hu (s : Layer N L) : sphereLaw N {x | layerMean (Function.update s i x) = 0} = 0 := by
    rcases (Set.eq_empty_or_nonempty {x | layerMean (Function.update s i x) = 0}) with he | ⟨x,hx⟩
    · rw [he, measure_empty]
    have hs : {x | layerMean (Function.update s i x) = 0} ⊆ {x} := by
      intro y hy
      exact mean_update_injective s i ((show layerMean (Function.update s i y) = 0 from hy).trans
        (show layerMean (Function.update s i x) = 0 from hx).symm)
    exact measure_mono_null hs (singleton_zero hN x)
  change (∫⁻ s : Layer N L, sphereLaw N {x | layerMean (Function.update s i x) = 0}
    ∂Vacuum.law N L) = _
  simp only [hu, lintegral_zero]

theorem mean_ne_zero (hN : 2 ≤ N.val) (L : ℕ+) (β : ℝ) :
    ∀ᵐ s ∂Stationary.law N L β, layerMean s ≠ 0 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ s ∂Vacuum.law N L, layerMean s ≠ 0
  simpa only [ae_iff, not_not] using mean_zero_null hN L

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
