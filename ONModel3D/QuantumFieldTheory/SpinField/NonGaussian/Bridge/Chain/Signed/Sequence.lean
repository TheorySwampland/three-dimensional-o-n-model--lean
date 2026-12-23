module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Residual

/-! A sequence of normalized experiments on varying finite graphs. The fourth-order input fixes every chain mass, and every marked moment converges along an ultrafilter to a polynomial in the number of chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LeeYang.Truncation Panel
variable {J : Type} [Fintype J] [DecidableEq J]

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
    ⟨Panel.background_nonneg _ (A i).double _ _,hi⟩)

theorem Sequence.component_limit (h : Sequence A U) (S : Finset J) (j : ℕ) :
    ∃ x : ℝ, ∀ k, Tendsto (fun i => (A i).component S j k) U (𝓝 x) := by
  obtain ⟨C,hC⟩ := h.time_bound j S.card
  obtain ⟨x,hx⟩ := Separation.bounded_limit U (f := fun i => (A i).component S j 0)
    (C := C) (hC.mono fun i hi =>
      ⟨((A i).component_bound S j).1,((A i).component_bound S j).2.trans hi⟩)
  refine ⟨x,fun k => ?_⟩
  have hp (m : ℕ) : Tendsto (fun i => (A i).power m) U (𝓝 1) :=
    tendsto_pi_nhds.mp h.masses m
  have hd := (hp j).sub (hp (j+k))
  rw [sub_self] at hd
  obtain ⟨B,hB⟩ := h.time_bound j (S.card*2)
  have hz : Tendsto (fun i => (A i).component S j 0 - (A i).component S j k) U (𝓝 0) :=
    tiny_product hB hd fun i => Marks.part_error _ (A i).ordinary (A i).unit
      (A i).double (A i).envelope _ _ _
  simpa only [sub_sub_cancel,sub_zero] using hx.sub hz

theorem Sequence.moment_limit (h : Sequence A U) (S : Finset J) :
    ∃ D : ℕ → ℝ, InCount D ∧
      ∀ k, Tendsto (fun i => (A i).moment k S) U (𝓝 (D k)) := by
  choose x hx using h.component_limit S
  refine ⟨fun k => ∑ j ∈ Finset.range (S.card+1), (k.choose j:ℝ) * x j,
    InCount.sum _ (u := fun j n => (n.choose j:ℝ) * x j) (fun j _ => InCount.weight j _),
    fun k => ?_⟩
  have ht := tendsto_finsetSum (Finset.range (S.card+1))
    (fun j _ => (hx j (k-j)).const_mul (k.choose j:ℝ))
  exact ht.congr fun i => (Marks.moment_choose _ (A i).ordinary (A i).unit
    (A i).double S k).symm

theorem Sequence.left_limit (h : Sequence A U) (S : Finset J) :
    ∃ L : ℕ → ℝ, (∀ k, Tendsto (fun i => (A i).left k S) U (𝓝 (L k))) ∧
      ∃ C : ℝ, ∀ k, 0 ≤ L k ∧ L k ≤ C := by
  obtain ⟨C,hC⟩ := h.vacuum S
  have hh (k : ℕ) : ∀ᶠ i in U, 0 ≤ (A i).left k S ∧ (A i).left k S ≤ C :=
    hC.mono fun i hi => ⟨((A i).left_bound k S).1,((A i).left_bound k S).2.trans hi⟩
  choose L hL using fun k => Separation.bounded_limit U (hh k)
  refine ⟨L,hL,C,fun k => ?_⟩
  exact ⟨ge_of_tendsto (hL k) ((hh k).mono fun _ a => a.1),
    le_of_tendsto (hL k) ((hh k).mono fun _ a => a.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
