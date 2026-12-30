module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A table whose radial vector has no energy at most three vanishes
under the stress scaling. The spectral gap gives a positive power of the
scale, which also bounds the operator between fixed heat factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (Templates SpinTwo scaled scaled_ball seed_compare)
open Selection.Letter.Packet.Field.Radial (System)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Critical.Interaction (Scales)
open Selection.Network.Mobius (Inner)
open Thermal.Infrared.Energy (cut)
open Planar.Stress.Insertion.Radial.Mirror (gap_above)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Column

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

variable {Z : Table}

private theorem high_price (hZ : Z ∈ Clean (Inner 0 (unit/64)))
    (hz : cut X.system.geometry.conformal X.system.geometry.bounded 3
      (Table.state (normalizedKernel g.Q) X.Δ Z) = 0) :
    ∃ A δ : ℝ, 0 < δ ∧ ∀ e L : ℝ, 0 < e → 2*e < L →
      Table.Priced hν g.F g.p g.Q (scaled X.Δ e Z) L (A*e^δ/L^(3+δ)) := by
  have hf := (Equator.Orbit.fixed_iff_scales hν g.raw g.probe g.cluster).mpr ⟨X.Δ,X.scales⟩
  obtain ⟨m,hm,hm'⟩ := Traction.slide_common_of_fixed hν g.raw g.probe hf g.cluster X.scales hZ
  have hpair := hm' 0 0 le_rfl (div_nonneg unit_pos.le (by norm_num))
  rw [Traction.slide_zero hZ] at hpair
  obtain ⟨δ,hδ,_,hgap⟩ := gap_above X.system.geometry.conformal X.system.geometry.bounded
    (X.system.finite 4)
  let z := Table.state (normalizedKernel g.Q) X.Δ Z
  have hd : Traction.Falls g.Q X.Δ (3+δ) 0 (2*‖z‖) Z := by
    intro r _ hr
    have h := Traction.flow_tail X.system.geometry.conformal X.system.geometry.bounded
      hδ hgap hr (Table.state (normalizedKernel g.Q) X.Δ Z)
    rwa [Traction.cut_flow _ _ hr,hz,map_zero,sub_zero] at h
  have h₀ : Z ∈ Clean (Inner 0 unit) := clean_mono (inner_mono (by linarith only [unit_pos])) hZ
  obtain ⟨C,hC,hc⟩ := Traction.rest_power hν (b := 3+δ) (by positivity)
  have h := hc g.raw g.probe g.cluster X.system hm (by positivity : 0 ≤ 2*‖z‖)
    le_rfl h₀ hpair.1 hpair.2 hd
  refine ⟨C*(m+2*‖z‖),δ,hδ,fun e L he hL => ?_⟩
  have hp := Traction.unscale_of_fixed hν g.raw g.probe hf g.cluster X.scales h₀
    (fun R hR => h R hR (by rw [mul_zero]; exact zero_le_one)) he hL
  rwa [add_sub_cancel_left] at hp

theorem high_zero (hZ : Z ∈ Clean (Inner 0 (unit/64)))
    (hz : cut X.system.geometry.conformal X.system.geometry.bounded 3
      (Table.state (normalizedKernel g.Q) X.Δ Z) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun e => g.op hW g.cell (scaled X.Δ e Z) a b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  obtain ⟨A,δ,hδ,hp⟩ := X.high_price hZ hz
  obtain ⟨C,_,hc⟩ := g.op_norm hW
  have hl : Tendsto (fun e : ℝ => C*(A*e^δ/L^(3+δ))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul A).div_const (L^(3+δ))).const_mul C
    rwa [Real.zero_rpow hδ.ne',mul_zero,zero_div,mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
  have hu : unit ≤ 1 := by unfold unit; norm_num
  have hd : e*unit ≤ L := (mul_le_of_le_one_right he.1.le hu).trans (by linarith only [he.2,hL])
  have h₀ : Z ∈ Clean (Inner 0 unit) := clean_mono (inner_mono (by linarith only [unit_pos])) hZ
  exact hc g.follows_cell hL (clean_mono (Traction.inner_unit_ball hd)
    (Traction.clean_scaled he.1 h₀)) h₁ h₂ (hp e L he.1 (by linarith only [he.2]))

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
