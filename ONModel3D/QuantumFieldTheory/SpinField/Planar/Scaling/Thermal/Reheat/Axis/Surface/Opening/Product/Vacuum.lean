module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Tail

/-! A fixed finite contraction has the same residual at the free
law of one thermal row and in its increasing finite samples.
The uniform higher-digit test obeys the row-specific angular bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix StatisticalMechanics
open Equator.Plane (block layer Bit)
open Equator.Plane.Weight (price price_nonneg)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern
local notation "volumes" => Filter.curry (atTop : Filter ℕ) (atTop : Filter ℕ)
local notation "bits" => (fun i : ℕ × ℕ => block (Prod.snd i) (layer (Prod.fst i)))

variable (β : Band) {F R : Finset Bit}

theorem fixed_entry (n : ℕ) (x y : Pattern R) :
    Tendsto (fun m => reduction (Equator.Plane.data (Surface.sample β n)) R
      (Equator.Plane.block m (Equator.Plane.layer n) \ R) x y) atTop
      (𝓝 (localState (Equator.Plane.data (Surface.sample β n)) R x y)) := by
  let q := Equator.Plane.data (Surface.sample β n)
  refine ((tendsto_reduction_apply q x y).comp (Equator.Plane.Limit.exhaust (Equator.Plane.layer n))).congr' ?_
  refine Eventually.of_forall fun m => ?_
  have hB : Equator.Plane.block m (Equator.Plane.layer n) ⊆ Equator.Plane.block m (Equator.Plane.layer m ∪ Equator.Plane.layer n) :=
    Equator.Plane.block_mono le_rfl Finset.subset_union_right
  have hfreeze : ∀ᵐ σ ∂q.toMeasure,
      ∀ i ∈ (Equator.Plane.block m (Equator.Plane.layer m ∪ Equator.Plane.layer n) \ R) \
        (Equator.Plane.block m (Equator.Plane.layer n) \ R), σ i = Equator.Plane.word PhaseDiagram.XY.aligned i := by
    filter_upwards [Surface.outside β n] with σ hσ i hi
    apply hσ
    intro hx
    have hi' := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_sdiff.mpr
        ⟨Equator.Plane.mem_block.mpr ⟨hx,(Equator.Plane.mem_block.mp hi'.1).2⟩,hi'.2⟩)
  exact congrArg (fun M => M x y)
    (Equator.Plane.Limit.frozen_reduction (sdiff_le_sdiff_right hB) hfreeze R)

theorem residual_tendsto_sampled
    (X : Matrix (Pattern F) (Pattern F) ℂ) :
    Tendsto (fun i => residualRead X (reduction (Equator.Plane.data (Surface.sample β i.1)) F (bits i \ F)))
      volumes (𝓝 (residualRead X (localState (Equator.Plane.data (XY.freeState β)) F))) := by
  refine ((residualRead X).continuous.tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  refine tendsto_nhds.mpr fun O hO hmem => eventually_curry_iff.mpr ?_
  filter_upwards [(Surface.Bridge.entry_limit β x y).eventually (hO.mem_nhds hmem)] with n hn
  exact (fixed_entry β n x y).eventually (hO.mem_nhds hn)

theorem vacuumAt_residual_sampled_compare
    (X : Matrix (Pattern F) (Pattern F) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ hF : F ⊆ block m (layer n),
      ‖vacuumAt (Surface.sample β n) _ - Wave.onRegion hF X (vacuumAt (Surface.sample β n) _)‖ ^ 2 ≤
        ‖vacuumAt (XY.freeState β) _ - Wave.onRegion hF X (vacuumAt (XY.freeState β) _)‖ ^ 2 + ε := by
  have h := (residual_tendsto_sampled β X).sub (residual_tendsto_free (XY.freeState β) X)
  rw [sub_self] at h
  have hh := eventually_curry_iff.mp (h.eventually_lt_const hε)
  filter_upwards [hh] with n hn
  filter_upwards [hn] with m hm
  intro hF
  rw [vacuumAt_residual_sq,vacuumAt_residual_sq]
  simpa only [add_comm ε] using (sub_lt_iff_lt_add.mp hm).le

theorem vacuumAt_residual_sampled_le
    (X : Matrix (Pattern F) (Pattern F) ℂ) {d ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ hF : F ⊆ block m (layer n),
      ‖vacuumAt (XY.freeState β) _ - Wave.onRegion hF X (vacuumAt (XY.freeState β) _)‖ ^ 2 ≤ d) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ hF : F ⊆ block m (layer n),
      ‖vacuumAt (Surface.sample β n) _ - Wave.onRegion hF X (vacuumAt (Surface.sample β n) _)‖ ^ 2 ≤ d + ε := by
  filter_upwards [h,vacuumAt_residual_sampled_compare β X hε] with n hn hc
  filter_upwards [hn,hc] with m hm hm'
  exact fun hF => (hm' hF).trans (add_le_add (hm hF) le_rfl)

theorem uniform_digits_sample (n : ℕ) (A : Finset Sweep.Site) {k m : ℕ} (hk : k ≤ m)
    {j : ℕ} (hF : block m A \ block k A ⊆ block j (layer n)) :
    ‖vacuumAt (Surface.sample β n) _ -
      uniformOnRegion hF (vacuumAt (Surface.sample β n) _)‖ ^ 2 ≤
        (Equator.Plane.Tail.quota β A k)^2 / 8 := by
  refine (vacuumAt_uniformOnRegion_sq (Surface.sample β n) hF (fun i => price β i.2)
    (fun i _ => price_nonneg β i.2) (fun i hi => ?_)).trans (price_sq_le_quota β A hk)
  exact (Equator.Plane.Weight.cube β (Equator.Plane.Weight.member.mpr
    (Equator.Plane.mem_block.mp (hF hi)).1)).pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
