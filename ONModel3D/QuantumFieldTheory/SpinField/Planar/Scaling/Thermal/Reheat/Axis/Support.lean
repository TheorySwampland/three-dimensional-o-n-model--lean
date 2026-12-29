module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Support.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Bounds
import Mathlib.Tactic.Linarith

/-! A subsequence of intrinsic dilations attains a supporting power
on the same heated infrared cluster set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter Real
open Equator.Rigid (line)
open scoped Topology

variable {S : LatticeFamily} {B P : FieldLaw 2} {G : ℝ → ℝ} {η c C : ℝ}

theorem support (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)
    (hP : B ∈ Infrared.cluster P G) :
    ∃ Q ∈ Infrared.cluster P G, ∃ (s : ℕ → ℝ) (q : ℝ),
      Tendsto (fun i => action (s i) B) atTop (𝓝 Q) ∧
      1 < q ∧ q < 3/2 ∧ 0 < line Q 1 ∧
      ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r^(-q) := by
  obtain ⟨M,hm⟩ := slope hS hg hη hc hC (hsub hP)
  let ε (n : ℕ) := 1 / ((n:ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s q hq hb using fun n => hm (ε n) (by unfold ε; positivity)
    (one_div_le_one_div_of_le one_pos (show 1 ≤ (n:ℝ) + 1 from le_add_of_nonneg_left
      (Nat.cast_nonneg _)) |>.trans_eq (by norm_num))
  obtain ⟨d,_,f,hf,hd⟩ := isCompact_Icc.tendsto_subseq (x := q) (fun i => abs_le.mp (hq i))
  let K := Infrared.cluster P G
  have : TopologicalSpace.MetrizableSpace K := ho.metrizable
  have : CompactSpace K := isCompact_iff_compactSpace.mp ho.isCompact
  let X (i : ℕ) : K := ⟨action (s (f i)) B,ho.invariant hP _⟩
  obtain ⟨Q,g,hg',hQ⟩ := CompactSpace.tendsto_subseq X
  have hq' := hd.comp hg'.tendsto_atTop
  have he' := he.comp (hf.tendsto_atTop.comp hg'.tendsto_atTop)
  have hline (r : ℝ) (hr : 0 < r) :
      Tendsto (fun i => line (X (g i)) r) atTop (𝓝 (line Q r)) := by
    have hl (Y : FieldLaw 2) : profile Y r / 2 = line Y r := by
      rw [component Y hr]
      ring
    have ht := (continuousOn_iff_continuous_domRestrict.mp
      (ho.continuousOn_profile hr)).continuousAt.tendsto.comp hQ
    change Tendsto (fun i => profile (X (g i)) r) atTop (𝓝 (profile Q r)) at ht
    simpa only [hl] using ht.div_const (2:ℝ)
  have hpower (r : ℝ) (hr : 0 < r) : line Q r ≤ line Q 1 * r ^ (-d) := by
    have hu := (((hq'.neg.mul_const (log r)).add (he'.mul_const (log r ^ 2))).rexp)
    rw [zero_mul,add_zero,mul_comm,← Real.rpow_def_of_pos hr] at hu
    refine le_of_tendsto_of_tendsto (hline _ hr) ((hline _ one_pos).mul hu) ?_
    refine Eventually.of_forall fun i => ?_
    simpa only [exp_log hr] using! hb (f (g i)) (log r)
  have hstrict := strict (ho.cluster_strict Q.property).2
  obtain ⟨h₁,h₂⟩ := Equator.Rigid.Special.Axis.bounds hstrict hpower
  refine ⟨Q,Q.property,s ∘ f ∘ g,d,?_,by linarith only [hη,h₁],
    by linarith only [hη,h₂],hstrict.positive _ one_pos,hpower⟩
  exact continuous_subtypeVal.continuousAt.tendsto.comp hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
