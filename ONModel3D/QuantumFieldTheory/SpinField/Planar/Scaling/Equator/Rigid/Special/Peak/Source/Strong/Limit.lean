module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A gain of one inverse power beyond the magnetic scale suffices to remove the entire constant remainder after taking the Cauchy limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair unitField)
open scoped Topology
open scoped Classical

variable {d η U B M L R T : ℝ} {x : Point 2} {P : LengthPair} {N : ℕ}
    {W F : Point 2 → ℝ}

def Compared (Y : ℝ → ℝ) (d : ℝ) (N : ℕ) :=
  ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ T > (0:ℝ), R^N ≤ T^(1/d) →
    ∀ M > (0:ℝ), R^N ≤ M^(1/d) →
      |Y T/T^(1/d) - Y M/M^(1/d)| ≤ C/R^(N+1)

theorem Compared.limit {Y : ℝ → ℝ} (h : Compared Y d N) (hd : 0 < d) (hn : 1 ≤ N) :
    ∃ B : ℝ, Tendsto (fun T : ℝ => Y T - B*T^(1/d)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := h
  let Z (T : ℝ) := Y T/T^(1/d)
  have hl := tendsto_rpow_atTop (one_div_pos.mpr hd)
  have hh : ∃ B, Tendsto Z atTop (𝓝 B) := by
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr
      ⟨inferInstance,fun ε hε => ?_⟩)
    have he := (tendsto_const_nhds (x := C)).div_atTop
      (tendsto_pow_atTop (by omega : N+1 ≠ 0))
    obtain ⟨R,hR,hr⟩ := (hc.and (he.eventually (gt_mem_nhds hε))).exists
    let I := {T : ℝ | 0 < T ∧ R^N ≤ T^(1/d)}
    have hi : I ∈ (atTop : Filter ℝ) :=
      (eventually_gt_atTop 0).and (hl.eventually_ge_atTop (R^N))
    refine ⟨Z '' I,image_mem_map hi,?_⟩
    rintro _ ⟨T,hT,rfl⟩ _ ⟨M,hM,rfl⟩
    rw [Real.dist_eq]
    exact (hR _ hT.1 hT.2 _ hM.1 hM.2).trans_lt hr
  obtain ⟨B,hB⟩ := hh
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr := (tendsto_rpow_atTop (inv_pos.mpr hn')).comp hl
  refine ⟨B,?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ?_ ((tendsto_const_nhds (x := C)).div_atTop hr)
  filter_upwards [hr.eventually hc,eventually_gt_atTop 0] with T hT ht
  let R := (T^(1/d))^((N:ℝ)⁻¹)
  have hp := rpow_pos_of_pos ht (1/d)
  have hv : R^N = T^(1/d) := rpow_inv_natCast_pow hp.le (by omega)
  have hu : |Z T - B| ≤ C/R^(N+1) := by
    refine le_of_tendsto (hB.const_sub (Z T)).abs ?_
    filter_upwards [eventually_gt_atTop 0,hl.eventually_ge_atTop (R^N)] with M hm hm'
    exact hT T ht hv.le M hm hm'
  have hs : 0 < R := by unfold R; positivity
  rw [pow_succ,hv] at hu
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu hp.le).trans_eq ?_)
  · rw [← abs_of_pos hp,← abs_mul,Function.comp_apply]
    unfold Z
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  change C/(T^(1/d)*R)*T^(1/d) = C/R
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
