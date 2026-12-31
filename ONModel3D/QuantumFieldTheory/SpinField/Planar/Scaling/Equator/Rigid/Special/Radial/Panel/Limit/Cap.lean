module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Limit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper and lower faces converge together to the weighted
jump of the time column. Compactness upgrades the joint limit
in height and position to the required uniform limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column germ germ_real)
open Axis.Purity.Insert.Rotation (sign π cellValue)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g) {V : Point 2 → Point 2} {s b τ : ℝ}

local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "U₀" => time R
local notation "κ" => (fun a : ℝ =>
  Equator.Loop.Time.Light.Plane.time hν (nested_le u hW) g.tends ((a:ℂ)*Complex.I))
local notation "P₀" => germ hW K


namespace Limit
set_option maxHeartbeats 900000 in
private theorem weight_continuous {N : VonNeumannAlgebra H} {A : H →L[ℂ] H} {x : H}
    (hV : Continuous V) (hA : A ∈ smooth U₀ N) (hx : κ (s-b) x ∈ orbit U₀)
    : Continuous (Trace.weight V s (Trace.jump P₀ (κ (s-b) x) A Ω)) := by
  have ho : Ω ∈ orbit U₀ := fixed_orbit fun t => Inversion.stationary (g := g) hW (t,0)
  have ht := Trace.continuous_current P₀ (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hx ho hA
  have hp : Continuous (fun z => point s z) :=
    (Cylinder.continuous_point (continuous_const (y := s))).comp
      ((continuous_const (y := (0:ℝ))).prodMk continuous_id)
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp (hV.comp hp)).smul
    (continuous_const.mul ((ht (π j)).comp (continuous_const.prodMk continuous_id)))

set_option maxHeartbeats 900000 in
private theorem joint {N : VonNeumannAlgebra H} {A : H →L[ℂ] H} {x : H}
    (hV : Continuous V) (hA : A ∈ smooth U₀ N) (hx : κ (s-b) x ∈ orbit U₀)
    (hb : 0 < b) (hd : 0 < s-b)
    {l : Filter (ℝ × ℂ)} {z : ℂ}
    (ht : Tendsto Prod.fst l (𝓝[>] (0:ℝ))) (hz : Tendsto Prod.snd l (𝓝 z)) :
    Tendsto (fun p => (above hW K V s b (κ (s-b) x) A) p.1 p.2 2 - (below hW K V s b x A) p.1 p.2 2) l (𝓝 (Trace.weight V s (Trace.jump P₀ (κ (s-b) x) A Ω) z)) := by
  have ho : Ω ∈ orbit U₀ := fixed_orbit fun t => Inversion.stationary (g := g) hW (t,0)
  have hv (j : Fin 3) (u : ℝ → ℝ) (hu : Continuous u) (h₀ : u 0 = s) :
      Tendsto (fun p : ℝ × ℂ => V (point (u p.1) p.2) j) l (𝓝 (V (point s z) j)) := by
    have hc := ((continuous_apply j).comp (hV.comp (Cylinder.continuous_point hu))).tendsto (0,z)
    rw [Function.comp_apply,Function.comp_apply,h₀] at hc
    exact hc.comp ((ht.mono_right nhdsWithin_le_nhds).prodMk_nhds hz)
  simp only [above,below,← Finset.sum_sub_distrib,Trace.weight]
  refine tendsto_finsetSum _ fun j _ => ?_
  have h₁ := (hv j (fun t => s+t) (continuous_const.add continuous_id) (add_zero s)).smul
    (upper hW K ht hz (smooth_orbit (Trace.smooth_adjoint hA) hx) hb j s)
  have h₂ := (hv j (fun t => s-t) (continuous_const.sub continuous_id) (sub_zero s)).smul
    (lower hW K ht hz (smooth_orbit hA ho) hd j x)
  have h := h₁.sub h₂
  rw [← smul_sub,neg_mul,neg_mul,neg_sub_neg,← mul_sub] at h
  exact h

private theorem restrict {r d : ℝ} {F : ℝ → ℂ → Fin 3 → ℂ} (h : Cylinder.Regular s d F) (hr : r ≤ d) :
    Cylinder.Regular s r F := fun τ ht hu => h τ ht (hu.trans (by linarith only [hr]))

set_option maxHeartbeats 900000 in
theorem cap_limit {N : VonNeumannAlgebra H} {A : H →L[ℂ] H} {x : H}
    (hV : Continuous V) (hA : A ∈ smooth U₀ N) (hx : κ (s-b) x ∈ orbit U₀)
    (hs : 0 < s) (hb : 0 < b) (hd : 0 < s-b)
    (hl : Cylinder.Regular s (s/50) (below hW K V s b x A)) (hu : Cylinder.Regular s (s/50) (above hW K V s b (κ (s-b) x) A)) :
    Tendsto (fun r => Cylinder.cap s r (above hW K V s b (κ (s-b) x) A) - Cylinder.cap s r (below hW K V s b x A)) (𝓝[>] 0)
      (𝓝 (∫ z, plateAt s z • Trace.weight V s (Trace.jump P₀ (κ (s-b) x) A Ω) z)) := by
  have hc := weight_continuous hW K hV hA hx
  have hm : Cylinder.Regular s (s/50) ((above hW K V s b (κ (s-b) x) A) - (below hW K V s b x A)) := fun τ ht h z hz i =>
    (hu τ ht h z hz i).sub (hl τ ht h z hz i)
  have hpos : 0 < s/50 := by positivity
  have hun : TendstoUniformlyOn
      (fun τ z => (above hW K V s b (κ (s-b) x) A - below hW K V s b x A) τ z 2)
      (Trace.weight V s (Trace.jump P₀ (κ (s-b) x) A Ω)) (𝓝[>] 0) (Metric.closedBall 0 (5*s)) := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).mp (tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_)
    intro z hz
    have h₂ : Tendsto Prod.snd ((𝓝[>] (0:ℝ)) ×ˢ 𝓝[Metric.closedBall 0 (5*s)] z) (𝓝 z) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact (((hc.tendsto z).comp h₂).prodMk_nhds
      (joint hW K hV hA hx hb hd tendsto_fst h₂)).mono_right (nhds_le_uniformity _)
  refine (Cylinder.cap_limit hs hm hpos hc hun).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hpos] with r hr
  exact Cylinder.cap_sub hs hr.1 (restrict hu hr.2) (restrict hl hr.2)

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
