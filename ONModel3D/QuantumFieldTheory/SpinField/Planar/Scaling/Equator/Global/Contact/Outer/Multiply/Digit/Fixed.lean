module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Ramp
import Mathlib.Tactic.Linarith

/-! The score can be read at a fixed precision before either the free
volume or its digit depth is chosen. Transfer the resulting insertion
to the sampled vacuum by the local density matrix limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Digit

open Filter MeasureTheory StatisticalMechanics Loop.Time.Light UniqueCFT.Entropy
open Plane (block layer sample)
open Plane.Bridge (Config)
open Entry (head Head observe Estimate)
open Entry.Reveal (seen)
open Recovery.Relay.Label (decode)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} {A P : Finset Sweep.Site}
    {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} {η : ℝ}
    {b : Config → K} {a : Config → K → Fin (N+1)}
    {f : ∀ k, Head A P k → K → Fin (N+1)}

theorem fixed_left (hν : IsFreeBoundaryState betaChi ν) (ha : A ⊆ P) (he : 0 < η)
    (h : ∀ᶠ n : ℕ in atTop, Estimate ν (seen P) (seen ↑(P \ A)) (seen ↑(layer n \ P)) b η)
    (hm : Measurable a)
    (hs : (∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen P) b j x -
      decode N (a x j)| ∂ν.toMeasure) ≤ η)
    (hf : Entry.Face ν.toMeasure A P a f) :
    ∀ᶠ k in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Entry.left ν.toMeasure (head A P k) (observe (block m (layer n) \ block k P))
        (Label.tag (f k)) ≤ 13 * η := by
  have hs' := Entry.eventually_score (f := fun k => f k ∘ head A P k) b hm hf he hs
  have hb := Finset.Subset.refl (∅ : Finset Sweep.Site)
  have hd : Disjoint P (∅ : Finset Sweep.Site) := Finset.disjoint_empty_right _
  filter_upwards [hs',(cost_small P).eventually_lt_const he] with k hk hc
  filter_upwards [h,Plane.Limit.eventually_layer P] with n hn hp
  have hq := Finset.empty_subset (layer n)
  filter_upwards [Entry.fixed_conditioning (A := A) hν hb hd hq he,
    eventually_ge_atTop k] with m hfix hkm
  have hg := hn.digit (Entry.measurable_head A P m) (Entry.measurable_rest _ _ _ n m)
    (Entry.measurable_head_seen ha m) (Entry.measurable_rest_seen m hq hd hb)
    (lift hkm (f k)) (Label.tag (lift hkm (f k))) hk (hfix (lift hkm (f k)))
  rw [Clamp.left_exterior _ hb hd hq] at hg
  exact (left_refine hν ha hkm (Plane.block_mono le_rfl hp) (f k)).trans
    ((add_le_add hg hc.le).trans (by linarith))

theorem sampled (hν : IsFreeBoundaryState betaChi ν) (ha : A ⊆ P) (he : 0 < η)
    (h : ∀ᶠ n : ℕ in atTop, Estimate ν (seen P) (seen ↑(P \ A)) (seen ↑(layer n \ P)) b η)
    (hm : Measurable a)
    (hs : (∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen P) b j x -
      decode N (a x j)| ∂ν.toMeasure) ≤ η)
    (hf : Entry.Face ν.toMeasure A P a f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hp : block k P ⊆ block m (layer n),
      ‖vacuumAt (sample n) _ -
        Wave.onRegion hp (insertion ν ha k (f k) r) (vacuumAt (sample n) _)‖ ^ 2 ≤
          14 * η + r * Fintype.card (K → Fin (N+1)) := by
  filter_upwards [fixed_left hν ha he h hm hs hf] with k hk
  rw [show 14 * η + r * Fintype.card (K → Fin (N+1)) =
    (13 * η + r * Fintype.card (K → Fin (N+1))) + η by linarith]
  apply vacuumAt_residual_sampled_le hν _ he
  filter_upwards [hk] with n hn
  filter_upwards [hn] with m hm'
  exact fun hp => (insertion_vacuum ν ha hp (f k) hr).trans (add_le_add hm' le_rfl)

end Digit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
