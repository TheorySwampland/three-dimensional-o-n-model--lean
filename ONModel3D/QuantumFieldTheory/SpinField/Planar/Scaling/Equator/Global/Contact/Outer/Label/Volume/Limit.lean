module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
public import UniqueCFT.Entropy.Mutual.Plane
public import Mathlib.Order.Filter.Curry

/-! # The exterior digit limit in a fixed free cube -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Volume

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open scoped Topology
open NonGaussian (betaChi)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s t R : Finset Plane.Bit}

theorem fixed_entry (n : ℕ) (x y : Pattern R) :
    Tendsto (fun m => reduction (Plane.data (Plane.sample n)) R
      (Plane.block m (Plane.layer n) \ R) x y) atTop
      (𝓝 (localState (Plane.data (Plane.sample n)) R x y)) := by
  let q := Plane.data (Plane.sample n)
  refine ((tendsto_reduction_apply q x y).comp (Plane.Limit.exhaust (Plane.layer n))).congr' ?_
  refine Eventually.of_forall fun m => ?_
  have hB : Plane.block m (Plane.layer n) ⊆ Plane.block m (Plane.layer m ∪ Plane.layer n) :=
    Plane.block_mono le_rfl Finset.subset_union_right
  have hfreeze : ∀ᵐ σ ∂q.toMeasure,
      ∀ i ∈ (Plane.block m (Plane.layer m ∪ Plane.layer n) \ R) \
        (Plane.block m (Plane.layer n) \ R), σ i = Plane.word PhaseDiagram.XY.aligned i := by
    filter_upwards [Plane.Weight.outside n] with σ hσ i hi
    apply hσ
    intro hx
    have hi' := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_sdiff.mpr
        ⟨Plane.mem_block.mpr ⟨hx,(Plane.mem_block.mp hi'.1).2⟩,hi'.2⟩)
  exact congrArg (fun M => M x y)
    (Plane.Limit.frozen_reduction (sdiff_le_sdiff_right hB) hfreeze R)

/-- Any exterior that eventually contains every digit in the active
finite layer has the same limit. -/
theorem fixed_exhaust (n : ℕ) (x y : Pattern R) {D : ℕ → Finset Plane.Bit}
    (hD : ∀ k : ℕ, ∀ᶠ m in atTop, Plane.block k (Plane.layer n) ⊆ D m) :
    Tendsto (fun m => reduction (Plane.data (Plane.sample n)) R (D m \ R) x y) atTop
      (𝓝 (localState (Plane.data (Plane.sample n)) R x y)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun m => ha.trans_le (Plane.Bridge.discard (Plane.sample n) x y (D m))
  intro b hb
  obtain ⟨k,hk⟩ := ((fixed_entry n x y).eventually_lt_const hb).exists
  exact (hD k).mono fun m hm =>
    (reduction_antitone (Plane.data (Plane.sample n)) x y (sdiff_le_sdiff_right hm)).trans_lt hk

private theorem iterated {β : Type*} [TopologicalSpace β]
    {f : ℕ × ℕ → β} {g : ℕ → β} {a : β}
    (h : ∀ᶠ n in atTop, Tendsto (fun m => f (n,m)) atTop (𝓝 (g n)))
    (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto f ((atTop : Filter ℕ).curry atTop) (𝓝 a) := by
  refine tendsto_nhds.mpr fun U ho ha => eventually_curry_iff.mpr ?_
  filter_upwards [h,hg.eventually (ho.mem_nhds ha)] with n hn hn'
  exact hn.eventually (ho.mem_nhds hn')

/-- The digit depth is chosen after the cube. No rate of growth of the
digit depth relative to the volume is required. -/
theorem joint_of_exhaust (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint s t)
    {D : ℕ × ℕ → Finset Plane.Bit}
    (hD : ∀ᶠ n in atTop, ∀ k : ℕ, ∀ᶠ m in atTop, Plane.block k (Plane.layer n) ⊆ D (n,m)) :
    Tendsto (fun i => Mutual.finiteJoint (Plane.data (Plane.sample i.1)) (D i) hd)
      ((atTop : Filter ℕ).curry atTop) (𝓝 (Mutual.localJoint (Plane.data ν) hd)) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  let x' := (split hd rfl).symm x
  let y' := (split hd rfl).symm y
  refine iterated (g := fun n => localState (Plane.data (Plane.sample n)) (s ∪ t) x' y') ?_
    (Plane.Bridge.entry_limit hν x' y')
  exact hD.mono fun n hn => fixed_exhaust n x' y' hn

theorem joint (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint s t) :
    Tendsto (fun i : ℕ × ℕ => Mutual.finiteJoint (Plane.data (Plane.sample i.1))
      (Plane.block i.2 (Plane.layer i.1)) hd)
      ((atTop : Filter ℕ).curry atTop) (𝓝 (Mutual.localJoint (Plane.data ν) hd)) :=
  joint_of_exhaust hν hd (Eventually.of_forall fun _ k =>
    (eventually_ge_atTop k).mono fun _ hk => Plane.block_mono hk (Finset.Subset.refl _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Volume
end
