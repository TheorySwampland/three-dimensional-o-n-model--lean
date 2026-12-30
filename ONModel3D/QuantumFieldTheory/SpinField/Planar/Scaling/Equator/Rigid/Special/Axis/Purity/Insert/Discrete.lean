module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Before passage to the limit the time column is sampled at a common
period. The finite divergence is a single table between two heat factors,
so its operator norm tends to zero by the price of the divergence. -/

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
open Selection.Network.Eliminate.Origin.Cap.Traction (slide)
open Planar.Stress (position)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

private theorem Grid.three (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {π : ℕ → Location → Site} {Z : Fin 3 → Table} {L a : ℝ}
    (hπ : g.Follows π) (hL : 0 < L) (ha : 16*L < a) (hZ : ∀ k, Z k ∈ Clean (ball 0 L)) :
    g.op hW π (∑ k, Z k) a a = ∑ k, g.op hW π (Z k) a a := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three,
    g.op_add hW hπ hL.le (Submodule.add_mem _ (hZ 0) (hZ 1)) (hZ 2) ha ha,
    g.op_add hW hπ hL.le (hZ 0) (hZ 1) ha ha]

namespace Column

def base (a e : ℝ) (k : Fin 3) : H →L[ℂ] H :=
  g.op hW (g.aligned (X.step*e)) (X.entry k e) a a

def moved (a e : ℝ) (k : Fin 3) : H →L[ℂ] H :=
  g.op hW (g.aligned (X.step*e)) (slide k (X.step*e) (X.entry k e)) a a

variable {a e L : ℝ}

theorem base_limit (ha : 0 < a) (k : Fin 3) :
    Tendsto (fun e => X.base hW a e k) (𝓝[>] 0) (𝓝 (X.value hW k a a)) :=
  X.vary hW k ha ha (π := fun e => g.aligned (X.step*e))
    fun _ he => g.follows_aligned (mul_pos X.templates.size.1 he)

theorem moved_clean (he : 0 < e) (h : 4*e < L) (k : Fin 3) :
    slide k (X.step*e) (X.entry k e) ∈ Clean (ball 0 L) := by
  obtain ⟨hs,hs',_⟩ := X.templates.size
  refine clean_mono ?_ (clean_place ((X.step*e) • QFTInfra.CFT.axis k)
    (X.clean k he (show 2*e < 3*e by linarith only [he])))
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball_zero_iff] at hx ⊢
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg (by positivity)]
  linarith only [hx,h,mul_le_of_le_one_left he.le hs']

theorem divergence (ha : 0 < a) :
    Tendsto (fun e => (X.step*e)⁻¹ • ∑ k, (X.moved hW a e k - X.base hW a e k))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let L := a/32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha]
  obtain ⟨C,_,hc⟩ := g.op_norm hW
  obtain ⟨hs,_,_,hd⟩ := X.templates.size
  have hl : Tendsto (fun e : ℝ => C*(X.M*e^X.δ/L^(4+X.δ))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((((Real.continuousAt_rpow_const 0 X.δ (Or.inr hd.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul X.M).div_const (L^(4+X.δ))).const_mul C
    rwa [Real.zero_rpow hd.ne',mul_zero,zero_div,mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < L/4 by positivity)] with e he
  have h₂ : 2*e < L := by linarith only [he.2,hL]
  have hZ (k : Fin 3) := X.clean k he.1 h₂
  have hY := X.moved_clean he.1 (show 4*e < L by linarith only [he.2])
  have hD (k : Fin 3) := Submodule.sub_mem _ (hY k) (hZ k)
  have hsum := Submodule.sum_mem (Clean (ball 0 L)) (t := Finset.univ) (fun k _ => hD k)
  have hp := g.follows_aligned (mul_pos hs he.1)
  have h := hc hp hL (Submodule.smul_mem _ (X.step*e)⁻¹ hsum) h₁ h₁
    (X.templates.divergence 0 e he.1 L h₂)
  rw [g.op_smul hW hp hL.le hsum h₁ h₁,Complex.coe_smul,g.three hW hp hL h₁ hD] at h
  simp only [fun k => g.op_sub hW hp hL.le (hY k) (hZ k) h₁ h₁] at h
  exact h

theorem tested (ha : 0 < a) (u v : H) :
    Tendsto (fun e => ∑ k, (X.step*e)⁻¹ •
      (⟪u,X.moved hW a e k v⟫_ℂ - ⟪u,X.base hW a e k v⟫_ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
    ((X.divergence hW ha).eval_const v)
  simpa only [_root_.smul_apply,_root_.sum_apply,_root_.sub_apply,
    inner_smul_right_eq_smul,inner_sum,inner_sub_right,Finset.smul_sum,_root_.zero_apply,inner_zero_right] using h

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
