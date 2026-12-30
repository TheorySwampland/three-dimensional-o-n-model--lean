module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Reading
import Mathlib.Tactic.Linarith

/-! Prepare the label indicators after pulling all rows back to the
coupling space. The same threshold controls the exterior information
and the action of each insertion on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator
open Recovery.Separation.Transfer (Square)
open Equator.Contact.Outer.Entry (head Head Estimate observe)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Recovery.Relay.Label (decode)
open Redraw (flag)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}

variable {E : Type*} {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → E}
    {A P : Sites} {I : Type} [Fintype I] [DecidableEq I]

theorem strong_select (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    {L : E → I} {F : ℕ → Config → I} {a : ∀ i k, Head (A i) (P i) k → I}
    (hF : ∀ j, Square ρ (fun i x => flag j (F i (π i x))) (fun x => flag j (L (g x))))
    (ha : ∀ i, Entry.Face (XY.freeState (β i)).toMeasure (A i) (P i) (F i) (a i)) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ k → Strong (A := A) (P := P) (k := k) ρ π g L
      (fun i => a i (k i)) := by
  exact Surface.Plane.Arm.Exhaust.diagonal_square
    (ν := fun i => (XY.freeState (β i)).toMeasure) (b := fun j i k σ => flag j (a i k (head (A i) (P i) k σ)))
    (a := fun j i σ => flag j (F i σ)) (f := fun j x => flag j (L (g x)))
    hπ (fun j i => ha i j) hF

variable [MeasurableSpace E] {η : ℝ}

def Price (β : ℕ → Band) {I : Type} [DecidableEq I] {k : ℕ → ℕ}
    (a : ∀ i, Head (A i) (P i) (k i) → I) (η : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    Entry.left (XY.freeState (β i)).toMeasure (head (A i) (P i) (k i))
      (observe (block m (layer n) \ block (k i) (P i))) (Label.tag (a i)) ≤ η

def Prepared (ρ : Measure Ξ) (β : ℕ → Band) (π : ℕ → Ξ → Config) (g : Ξ → E)
    (ha : ∀ i, A i ⊆ P i) (η : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : E → I)
    (a : ∀ i l, Head (A i) (P i) l → I) (r : ℝ) (hr : 0 < r) (d : ℕ → ℕ),
    (∀ j, MeasurableSet (L ⁻¹' {j})) ∧
    ∀ k : ℕ → ℕ, d ≤ k →
      Strong (A := A) (P := P) (k := k) ρ π g L (fun i => a i (k i)) ∧
      Price (A := A) (P := P) (k := k) β (fun i => a i (k i)) (13*η) ∧
      ∀ {U : Ultrafilter ℕ} {V : Ultrafilter Index}, (U : Filter ℕ) ≤ atTop →
        (V : Filter Index) ≤ mesh U →
        let B := insertionTable β ha k (fun i => a i (k i)) hr
        ‖Ultra.vector V (Surface.state β) - B.read V (Ultra.vector V (Surface.state β))‖ ^ 2 ≤ 15 * η

theorem prepare {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
    {L : E → K → Fin (N+1)} {F : ℕ → Config → K → Fin (N+1)} {b : ℕ → Config → K}
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (ha : ∀ i, A i ⊆ P i) (he : 0 < η)
    (h : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Estimate (XY.freeState (β i)) (seen (P i)) (seen ↑(P i \ A i)) (seen ↑(layer n \ P i)) (b i) η)
    (hL : ∀ j, MeasurableSet (L ⁻¹' {j}))
    (hm : ∀ i j, MeasurableSet[seen (P i)] (F i ⁻¹' {j}))
    (hF : ∀ j, Square ρ (fun i x => flag j (F i (π i x))) (fun x => flag j (L (g x))))
    (hs : ∀ᶠ i in atTop, (∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState (β i)).toMeasure (seen (P i))
        (b i) j x - decode N (F i x j)| ∂(XY.freeState (β i)).toMeasure) ≤ η) :
    Prepared ρ β π g ha η := by
  let I := K → Fin (N+1)
  let r := η / ((Fintype.card I : ℝ) + 1)
  have hr : 0 < r := div_pos he (by positivity)
  have hn : r * Fintype.card I ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
      (div_mul_cancel₀ η (by positivity : (Fintype.card I : ℝ) + 1 ≠ 0))
  choose a ha' using fun i => Entry.approx_split (ν := (XY.freeState (β i)).toMeasure) (ha i) (hm i)
  have hf (i : ℕ) : Entry.Face (XY.freeState (β i)).toMeasure (A i) (P i) (F i) (a i) := ha' i
  obtain ⟨d,hd⟩ := strong_select hπ hF hf
  let q (i l : ℕ) := ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    Entry.left (XY.freeState (β i)).toMeasure (head (A i) (P i) l)
      (observe (block m (layer n) \ block l (P i))) (Label.tag (a i l)) ≤ 13*η
  let w (i l : ℕ) := ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ hp : block l (P i) ⊆ block m (layer n),
      ‖vacuumAt (Surface.sample (β i) n) _ -
        Wave.onRegion hp (insertion (XY.freeState (β i)) (ha i) l (a i l) r)
          (vacuumAt (Surface.sample (β i) n) _)‖ ^ 2 ≤ 14*η + r * Fintype.card I
  have hh : ∀ᶠ i in atTop, ∀ᶠ l in atTop, q i l ∧ w i l := by
    filter_upwards [h,hs] with i hi hi'
    have hm' : Measurable (F i) :=
      measurable_to_countable' fun j => Entry.Reveal.seen_le _ _ (hm i j)
    exact (Digit.fixed_left (β i) (ha i) he hi hm' hi' (hf i)).and
      (Digit.sampled (β i) (ha i) he hi hm' hi' (hf i) hr)
  obtain ⟨D,hD⟩ := threshold hh
  refine ⟨I,inferInstance,inferInstance,L,a,r,hr,d ⊔ D,hL,?_⟩
  intro k hk
  have hk' := hD k (le_trans le_sup_right hk)
  refine ⟨hd k (le_trans le_sup_left hk),hk'.mono fun _ hi => hi.1,?_⟩
  intro U V hU hV T
  refine le_of_tendsto (residual β V T.family) ?_
  have hw : ∀ᶠ p in V, ∀ hp : low P k p ⊆ Patch.total p,
      ‖(Surface.state β).val p - Wave.onRegion hp (T.matrix p) ((Surface.state β).val p)‖ ^ 2 ≤
        14*η + r * Fintype.card I := by
    apply Filter.Eventually.filter_mono hV
    exact eventually_mesh.mpr ((hk'.filter_mono hU).mono fun _ hi => hi.2)
  filter_upwards [hw,fit hV P k] with p hp hfit
  have hb : low P k p ⊆ Patch.total p := (low_bits hfit.1).trans hfit.2
  rw [T.family_apply hb]
  exact (hp hb).trans (by linarith only [hn])

variable {k : ℕ → ℕ} {a : ∀ i, Entry.Head (A i) (P i) (k i) → I}

omit [Fintype I] in

theorem Price.exterior (h : Price (k := k) β a η) :
    ∀ᶠ i in atTop, ∀ F : Finset Bit, Disjoint F (block (k i) (P i)) →
      Entry.left (XY.freeState (β i)).toMeasure (Entry.head (A i) (P i) (k i)) (Entry.observe F) (Label.tag (a i)) ≤ η := by
  filter_upwards [h] with i hi
  intro F hF
  obtain ⟨n,hn,hN⟩ := (hi.and (Equator.Plane.Limit.eventually_layer (F.image Prod.fst))).exists
  have hMF : ∀ᶠ m in atTop, F ⊆ block m (layer n) := by
    change ∀ᶠ m in atTop, ∀ b ∈ F, b ∈ block m (layer n)
    refine (eventually_all_finset F).mpr fun b hb => ?_
    exact (eventually_gt_atTop b.2).mono fun _ hm =>
      Equator.Plane.mem_block.mpr ⟨hN (Finset.mem_image_of_mem Prod.fst hb),hm⟩
  obtain ⟨m,hm,hM⟩ := (hn.and hMF).exists
  let D := block m (layer n) \ block (k i) (P i)
  have hFD : F ⊆ D := fun _ hb =>
    Finset.mem_sdiff.mpr ⟨hM hb,Finset.disjoint_left.mp hF hb⟩
  change Entry.left (XY.freeState (β i)).toMeasure (Entry.head (A i) (P i) (k i))
    (Wave.restrictBits hFD ∘ Entry.observe D) (Label.tag (a i)) ≤ η
  exact (left_coarsen (XY.freeState (β i)).toMeasure _ (Entry.measurable_observe D) (Wave.restrictBits hFD) _).trans hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
