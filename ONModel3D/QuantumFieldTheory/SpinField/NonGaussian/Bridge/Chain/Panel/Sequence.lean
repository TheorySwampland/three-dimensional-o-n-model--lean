module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Polynomial

/-! Pass normalized experiments to an arbitrary ultrafilter. The fourth-order input alone forces every ordinary pairing mass to tend to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

open LeeYang.Truncation
variable {ι : Type} {f : Filter ι} {U : Ultrafilter ι} {A : ι → Trial J}

structure Sequence (A : ι → Trial J) (f : Filter ι) : Prop where
  second : Tendsto (fun i => (A i).power 2) f (𝓝 1)
  time : ∀ m, ∃ C : ℝ, ∀ᶠ i in f, (A i).time 1 m ≤ C
  vacuum : ∀ S, ∃ C : ℝ, ∀ᶠ i in f, (A i).read S 1 ≤ C

theorem Sequence.mono (h : Sequence A f) {g : Filter ι} (hg : g ≤ f) : Sequence A g :=
  ⟨h.second.mono_left hg,fun m => (h.time m).imp fun _ he => he.filter_mono hg,
    fun S => (h.vacuum S).imp fun _ he => he.filter_mono hg⟩

theorem Sequence.time_bound (h : Sequence A f) (k m : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in f, (A i).time k m ≤ C := by
  obtain ⟨C,hC⟩ := h.time m
  refine ⟨(2^m * 2)^k * (1+C),hC.mono fun i hi => ((A i).time_bound k m).trans ?_⟩
  gcongr

theorem Sequence.masses (h : Sequence A U) : Tendsto (fun i => (A i).power) U (𝓝 1) := by
  have hh (k : ℕ) := Separation.bounded_limit U (f := fun i => (A i).power k)
    (Eventually.of_forall fun i => (A i).power_bound k)
  choose a ha using hh
  have ht : Tendsto (fun i => (A i).power) U (𝓝 a) := tendsto_pi_nhds.mpr ha
  have hs : pack a ∈ LeeYang.splitClosure := isClosed_closure.mem_of_tendsto
    ((pack_cont.tendsto a).comp ht) (.of_forall fun i => (A i).power_split)
  have hz : a 0 = 1 := tendsto_nhds_unique (ha 0) (tendsto_const_nhds.congr
    fun i => (Projection.power_zero (A i).graph (A i).w 1).symm)
  have ho : a 1 = 1 := tendsto_nhds_unique (ha 1) (tendsto_const_nhds.congr
    fun i => (A i).power_one.symm)
  rwa [pack_unit hs hz ho (tendsto_nhds_unique (ha 2) h.second)] at ht

theorem Sequence.vacuum_limit (h : Sequence A U) (S : Finset J) :
    ∃ B, Tendsto (fun i => (A i).read S 1) U (𝓝 B) := by
  obtain ⟨C,hc⟩ := h.vacuum S
  exact Separation.bounded_limit U (C := C) (hc.mono fun i hi =>
    ⟨background_nonneg _ (A i).double _ _,hi⟩)

theorem tiny_product {x y z : ι → ℝ} {C : ℝ} (hx : ∀ᶠ i in f, x i ≤ C)
    (hy : Tendsto y f (𝓝 0)) (hz : ∀ i, |z i| ≤ Real.sqrt (x i) * Real.sqrt (y i)) :
    Tendsto z f (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
    (show Tendsto (fun i => Real.sqrt C * Real.sqrt (y i)) f (𝓝 0) by
      simpa using hy.sqrt.const_mul (Real.sqrt C))
  exact hx.mono fun i hi => (hz i).trans (by gcongr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
