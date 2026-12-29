module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Bounds
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A supporting power on an actual law in each orbit closure.
Only compactness and the actual two-point growth are used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Critical Collision NonGaussian Orbit Real Filter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}

theorem support (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) :
    ∃ Q ∈ clusterLaws ν S p, ∃ (s : ℕ → ℝ) (q : ℝ),
      Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q) ∧
      1 < q ∧ q < 3 / 2 ∧ 0 < line Q 1 ∧
      ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q) := by
  obtain ⟨η,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨M,hm⟩ := slope hg hν hS hp hP
  let ε (n : ℕ) := 1 / ((n:ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s q hq hb using fun n => hm (ε n) (by unfold ε; positivity)
    (one_div_le_one_div_of_le one_pos (show 1 ≤ (n:ℝ) + 1 from le_add_of_nonneg_left
      (Nat.cast_nonneg _)) |>.trans_eq (by norm_num))
  obtain ⟨d,_,f,hf,hd⟩ := isCompact_Icc.tendsto_subseq (x := q) (fun i => abs_le.mp (hq i))
  let K := clusterLaws ν S p
  have : TopologicalSpace.MetrizableSpace K := clusterLaws_metrizable hν hS hp
  have : CompactSpace K := isCompact_iff_compactSpace.mp (clusterLaws_compact hν hS hp)
  let X (i : ℕ) : K := ⟨timeAct p (s (f i)) P,timeAct_mem hν hS hp hP _⟩
  obtain ⟨Q,g,hg',hQ⟩ := CompactSpace.tendsto_subseq X
  have hq' := hd.comp hg'.tendsto_atTop
  have he' := he.comp (hf.tendsto_atTop.comp hg'.tendsto_atTop)
  have hline (r : ℝ) (hr : 0 < r) :
      Tendsto (fun i => line (X (g i)) r) atTop (𝓝 (line Q r)) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_line hν hS hp hr)).continuousAt.tendsto.comp hQ
  have hpower (r : ℝ) (hr : 0 < r) : line Q r ≤ line Q 1 * r ^ (-d) := by
    have hu := (((hq'.neg.mul_const (log r)).add
      (he'.mul_const (log r ^ 2))).rexp)
    rw [zero_mul,add_zero,mul_comm,← Real.rpow_def_of_pos hr] at hu
    refine le_of_tendsto_of_tendsto (hline _ hr) ((hline _ one_pos).mul hu) ?_
    refine Eventually.of_forall fun i => ?_
    simpa only [exp_log hr] using! hb (f (g i)) (log r)
  have hstrict := hg.strict hν hS hp Q.property
  obtain ⟨h₁,h₂⟩ := bounds hstrict hpower
  refine ⟨Q,Q.property,s ∘ f ∘ g,d,?_,by linarith only [hg.gap,h₁],
    by linarith only [hg.gap,h₂],hstrict.positive _ one_pos,hpower⟩
  exact continuous_subtypeVal.continuousAt.tendsto.comp hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
