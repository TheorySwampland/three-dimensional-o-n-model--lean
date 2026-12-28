module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.High
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Block
import UniqueCFT.Conformal.Tube.Ordered
import Mathlib.Analysis.SpecificLimits.Basic

/-! An original-lattice criterion for every infrared endpoint to
scale and be conformal. The forward implication uses only an unbounded
set of balanced orders. The converse works at every large dyadic
radius with no allowance for a delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat.Reconstruction (favorable inverted)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open UniqueCFT.Tube (ordered_nonempty ordered_injective)
open scoped Topology

def Readings (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) : Prop :=
  ∃ᶠ d in atTop, Block T q u hu d

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ}
  {Q P Y : FieldLaw 2} {η c C : ℝ}
  (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
  (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
  (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
  (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
  (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)

include hS h hT hq hz hl ho hg hc

theorem Block.of_conformal
    (hf : ∀ Y ∈ Infrared.cluster P (profile P), ∃ Δ, Scales Y Δ ∧ Conformal (componentKernel Y) Δ)
    (d : ℕ) : Block T q u h.pos d := by
  let W := {Y : Config 2 (d+d) | Function.Injective Y ∧ Away Y}
  obtain ⟨y,hy⟩ := ordered_nonempty (d+d)
  have hi := ordered_injective hy
  have hw : Away y := fun i e => (hy i).1.ne' (congrFun e 0)
  refine ⟨W,1,⟨fun _ hz => hz.1,y,hi,?_⟩,?_⟩
  · filter_upwards [(UniqueCFT.isOpen_distinct_config _).eventually_mem hi,
      Equator.Rigid.Reflect.near hw] with y' hi' hw'
    exact subset_closure (show y' ∈ W from ⟨hi',hw'⟩)
  intro X hx
  refine ⟨hx.2,fun ε hε => ?_⟩
  have read (Z : Config 2 (d+d)) (hi : Function.Injective Z) (ha : Away Z) :
      ∀ᶠ n in atTop, Reads T q u h.pos Z ε n := by
    have he := ho.eventual_radii (A := favorable Z ε) hS h hT hq hz hl hg hc
      (fun Y hY _ _ _ hr => by
        obtain ⟨e,hd,hf'⟩ := hf Y hY
        exact hr.favorable_of_conformal hS hd hf' hi ha ε hε)
    have ht : Tendsto (fun n : ℕ => (n:ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
    filter_upwards [ht.eventually he] with n hn
    exact hn.frequently.mono fun _ hi => (dyadic_iff _ _ _ n).mpr hi
  filter_upwards [read X hx.1 hx.2,read (positions X) (inverted hx.1)
    (Equator.Rigid.Reflect.away hx.2)] with n hl hr
  exact ⟨0,hl,hr⟩

include hC

theorem Readings.conformal (ha : Readings T q u h.pos)
    (hY : Y ∈ Infrared.cluster P (profile P)) :
    Scales Y (axisDimension Y) ∧ 1/2 < axisDimension Y ∧ axisDimension Y < 3/4 ∧
    Conformal (componentKernel Y) (axisDimension Y) := by
  have hm := ho.cluster_subset hS h hT hq hz hl hg hc hY
  exact conformal_of_high hS hg ho.strict.gap hc hC hm
    (ha.mono fun _ hb => hb.trial hS h hT hq hz hl ho hg hc hC hY)

theorem readings_iff :
    Readings T q u h.pos ↔ ∀ Y ∈ Infrared.cluster P (profile P),
      ∃ Δ, Scales Y Δ ∧ Conformal (componentKernel Y) Δ := by
  constructor
  · intro ha Y hY
    obtain ⟨hs,_,_,hf⟩ := ha.conformal hS h hT hq hz hl ho hg hc hC hY
    exact ⟨_,hs,hf⟩
  exact fun hf => (Eventually.of_forall (Block.of_conformal hS h hT hq hz hl ho hg hc hf)).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
