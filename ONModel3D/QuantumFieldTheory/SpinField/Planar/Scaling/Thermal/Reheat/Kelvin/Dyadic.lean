module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Block
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Block
import Mathlib.Analysis.SpecificLimits.Basic

/-! A dyadic lattice experiment first identifies an offset of the
endpoint. Translation and inversion move the identity back to the
endpoint without assuming that dilations already fix the field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat.Reconstruction (favorable)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ}
  {Q P Y : FieldLaw 2} {G : ℝ → ℝ} {η c C : ℝ} {d : ℕ}

private theorem dyadic (hS : IsRawField S) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ r, flow P G r ∈ family S) (hY : Y ∈ Infrared.cluster P G) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ r : ℕ, ∃ t : ℝ,
      Tendsto (fun j => flow P G (((n j + r : ℕ) : ℝ) * Real.log 2))
        atTop (𝓝 (action t Y)) := by
  obtain ⟨s,hs,hy⟩ := ho.realize hY
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let n := fun j => ⌈s j / Real.log 2⌉₊
  let δ := fun j => (n j : ℝ) * Real.log 2 - s j
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hs.atTop_div_const hp)
  have he : ∀ᶠ j in atTop, δ j ∈ Set.Icc 0 (Real.log 2) := by
    filter_upwards [hs.eventually_ge_atTop 0] with j hj
    simpa only [Nat.add_zero,Nat.cast_one,one_mul] using log_window 0 1 one_pos (s j) hj
  obtain ⟨v,hv,hw⟩ := exists_seq_forall_of_frequently he.frequently
  obtain ⟨a,_,k,hk,ht⟩ := isCompact_Icc.tendsto_subseq hw
  refine ⟨n ∘ v ∘ k,(hn.comp hv).comp hk.tendsto_atTop,fun r => ⟨a+r*Real.log 2,?_⟩⟩
  have hl := hg.moving_action ho.strict.gap hc hC hS
    (Y := flow P G ∘ s ∘ v ∘ k) (fun _ => hm _)
    ((hy.1.comp hv).comp hk.tendsto_atTop) (ht.add_const (r*Real.log 2))
  simp only [Function.comp_apply,ho.action_flow] at hl
  refine hl.congr fun i => ?_
  simp only [Function.comp_apply,δ,Nat.cast_add]
  congr 1
  ring

variable (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)

include hS h hT hq hz hl ho hg hc hC

theorem Block.trial (hb : Block T q u h.pos d) (hY : Y ∈ Infrared.cluster P G) :
    Trial S Y d := by
  obtain ⟨n,hn,ha⟩ := dyadic hS ho hg hc hC (ho.flow_mem hS h hT hq hz hl hg hc) hY
  obtain ⟨r,W,hw,ht⟩ := hb.select hn
  obtain ⟨t,hy⟩ := ha r
  have hu : Tendsto (fun i => (((n i + r : ℕ) : ℝ) * Real.log 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i => Nat.le_add_right (n i) r) hn)).atTop_mul_const (Real.log_pos (by norm_num))
  have test (X : Config 2 (d+d))
      (he : ∀ ε > (0:ℝ), ∃ᶠ j in atTop, Reads T q u h.pos X ε (n j+r)) :
      Test S (action t Y) X := by
    intro ε hε
    refine RowTest.realization (A := favorable X ε) hS h hT hq hz hl ho hg hc ?_
    exact ⟨fun i => Real.exp (((n i+r : ℕ) : ℝ)*Real.log 2),fun _ => Real.exp_pos _,
      Real.tendsto_exp_atTop.comp hu,hy,(he ε hε).mono fun _ hj =>
        hj.mono fun _ hi => (dyadic_iff _ _ _ _).mp hi⟩
  have htrial : Trial S (action t Y) d := by
    refine ⟨W,hw,fun X hx => ?_⟩
    obtain ⟨hz',he⟩ := ht X hx
    exact ⟨hz',test X (fun ε hε => (he ε hε).mono fun _ hj => hj.1),
      test (positions X) (fun ε hε => (he ε hε).mono fun _ hj => hj.2)⟩
  have hm := ho.cluster_subset hS h hT hq hz hl hg hc (ho.invariant hY t)
  have hf := (htrial.double hS hg ho.strict.gap hc hC hm
    (show 0 < (Real.exp (-t))^2 by positivity)).2
  rw [Real.sqrt_sq (Real.exp_pos _).le] at hf
  change Trial S (action (-t) (action t Y)) d at hf
  rwa [← ho.action_add hY,neg_add_cancel,ho.action_zero hY] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
