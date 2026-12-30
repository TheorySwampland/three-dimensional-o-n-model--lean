module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Condition
import Mathlib.Tactic.Linarith

/-! Choose a fixed label precision on one row. Refining the
remaining digits costs a vanishing high-digit error, so the same
precision controls the finite-sample vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Digit

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open StatisticalMechanics
open Equator.Plane (Bit block layer)
open Equator.Plane.Tail (quota)
open Equator.Contact.Outer.Multiply.Digit
open Equator.Contact.Outer.Entry (head Head observe Estimate)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Recovery.Relay.Label (decode)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (β : Band) {A P : Finset Sweep.Site} {k m : ℕ} {D : Finset Bit}

theorem law_ratio
    (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D)
    (x : Head A P k) (y : Pattern (D \ block m P)) (u w : extra A P k m) :
    Multiply.Digit.law (XY.freeState β) A P k m D ((x,u),y) ≤ Real.exp (quota β P k) * Multiply.Digit.law (XY.freeState β) A P k m D ((x,w),y) := by
  rw [law_registers (XY.freeState β) ha h hp,law_registers (XY.freeState β) ha h hp]
  let d (i : Bit) := Equator.Plane.Weight.price β i.2
  have hD : high P k m ⊆ D := Finset.sdiff_subset.trans hp
  refine (Channel.Tail.pattern_ratio hD d (fun _ _ => Equator.Plane.Weight.price_nonneg _ _)
    (fun i _ => Equator.Plane.Weight.free_pair (XY.freeState_free (Surface.Plane.positive β).le) i) _ _ (registers_agree ha h hp x y u w)).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg
  have hs := Equator.Plane.Tail.remainder β P h
  rw [← Finset.mul_sum] at hs
  change 4 * (∑ i ∈ high P k m, d i) ≤ _ at hs
  linarith only [hs,Equator.Plane.Tail.quota_nonneg β P k]

def cost (P : Finset Sweep.Site) (k : ℕ) := 8 * (Real.exp (quota β P k) - 1)

theorem cost_small (P : Finset Sweep.Site) : Tendsto (cost β P) atTop (𝓝 0) := by
  unfold cost
  simpa only [Real.exp_zero,sub_self,mul_zero] using
    (((Equator.Plane.Tail.small β P).rexp.sub_const 1).const_mul 8)

theorem left_refine {I : Type} [DecidableEq I]
    (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D) (a : Head A P k → I) :
    Entry.left (XY.freeState β).toMeasure (head A P k) (observe (D \ block k P)) (Label.tag a) ≤
      Entry.left (XY.freeState β).toMeasure (head A P m) (observe (D \ block m P)) (Label.tag (lift h a)) +
        cost β P k := by
  let p := Multiply.Digit.law (XY.freeState β) A P k m D
  rw [left_low _ ha h hp,left_lift _ h,
    Entry.left_joint _ ((measurable_tail A P k m).prodMk (Entry.measurable_observe _)) _
      (p := fun z => p ((z.1,z.2.1),z.2.2)) (law_low (XY.freeState β) A P k m D),
    Entry.left_joint _ (Entry.measurable_observe _) _ (p := p) (fun _ _ => rfl)]
  exact move_high (Label.tag a) (fun _ => measureReal_nonneg) (sum_law (XY.freeState β) A P k m D)
    (Real.one_le_exp (Equator.Plane.Tail.quota_nonneg β P k)) (law_ratio β ha h hp)

variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {η : ℝ}
    {b : Config → K} {a : Config → K → Fin (N+1)}
    {f : ∀ k, Head A P k → K → Fin (N+1)}

theorem fixed_left (ha : A ⊆ P) (he : 0 < η)
    (h : ∀ᶠ n : ℕ in atTop, Estimate (XY.freeState β) (seen P) (seen ↑(P \ A)) (seen ↑(layer n \ P)) b η)
    (hm : Measurable a)
    (hs : (∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState β).toMeasure (seen P) b j x -
      decode N (a x j)| ∂(XY.freeState β).toMeasure) ≤ η)
    (hf : Entry.Face (XY.freeState β).toMeasure A P a f) :
    ∀ᶠ k in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Entry.left (XY.freeState β).toMeasure (head A P k) (observe (block m (layer n) \ block k P))
        (Label.tag (f k)) ≤ 13 * η := by
  have hs' := Entry.eventually_score (f := fun k => f k ∘ head A P k) b hm hf he hs
  have hb := Finset.Subset.refl (∅ : Finset Sweep.Site)
  have hd : Disjoint P (∅ : Finset Sweep.Site) := Finset.disjoint_empty_right _
  filter_upwards [hs',(cost_small β P).eventually_lt_const he] with k hk hc
  filter_upwards [h,Equator.Plane.Limit.eventually_layer P] with n hn hp
  have hq := Finset.empty_subset (layer n)
  filter_upwards [Surface.Plane.Arm.Collar.Entry.fixed_conditioning (A := A) β hb hd hq he,
    eventually_ge_atTop k] with m hfix hkm
  have hg := hn.digit (Entry.measurable_head A P m) (Entry.measurable_rest _ _ _ n m)
    (Entry.measurable_head_seen ha m) (Entry.measurable_rest_seen m hq hd hb)
    (lift hkm (f k)) (Label.tag (lift hkm (f k))) hk (hfix (lift hkm (f k)))
  rw [Clamp.left_exterior _ hb hd hq] at hg
  exact (left_refine β ha hkm (Equator.Plane.block_mono le_rfl hp) (f k)).trans
    ((add_le_add hg hc.le).trans (by linarith))

theorem sampled (ha : A ⊆ P) (he : 0 < η)
    (h : ∀ᶠ n : ℕ in atTop, Estimate (XY.freeState β) (seen P) (seen ↑(P \ A)) (seen ↑(layer n \ P)) b η)
    (hm : Measurable a)
    (hs : (∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState β).toMeasure (seen P) b j x -
      decode N (a x j)| ∂(XY.freeState β).toMeasure) ≤ η)
    (hf : Entry.Face (XY.freeState β).toMeasure A P a f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hp : block k P ⊆ block m (layer n),
      ‖vacuumAt (Surface.sample β n) _ -
        Wave.onRegion hp (insertion (XY.freeState β) ha k (f k) r) (vacuumAt (Surface.sample β n) _)‖ ^ 2 ≤
          14 * η + r * Fintype.card (K → Fin (N+1)) := by
  filter_upwards [fixed_left β ha he h hm hs hf] with k hk
  rw [show 14 * η + r * Fintype.card (K → Fin (N+1)) =
    (13 * η + r * Fintype.card (K → Fin (N+1))) + η by linarith]
  apply Product.vacuumAt_residual_sampled_le β _ he
  filter_upwards [hk] with n hn
  filter_upwards [hn] with m hm'
  exact fun hp => (insertion_vacuum (XY.freeState β) ha hp (f k) hr).trans (add_le_add hm' le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Digit
end
