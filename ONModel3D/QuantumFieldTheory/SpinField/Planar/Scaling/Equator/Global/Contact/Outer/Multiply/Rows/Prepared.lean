module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.High
import Mathlib.Tactic.Linarith

/-! A single finite alphabet and regularization parameter work for
all later choices of the physical digit depths and free-box limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open MeasureTheory StatisticalMechanics Recovery.Separation.Transfer
open Equator.Plane.Bridge (Config)
open Entry (head Head Estimate observe)
open Entry.Reveal (seen)
open Recovery.Relay.Label (decode)
open NonGaussian (betaChi)
open Redraw (flag)

variable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → E}
    {A P : Sites} {η : ℝ}

theorem threshold {q : ℕ → ℕ → Prop} (h : ∀ᶠ i in atTop, ∀ᶠ l in atTop, q i l) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ k → ∀ᶠ i in atTop, q i (k i) := by
  classical
  have hx (i : ℕ) : ∃ d : ℕ, (∀ᶠ l in atTop, q i l) → ∀ l ≥ d, q i l := by
    by_cases hi : ∀ᶠ l in atTop, q i l
    · obtain ⟨d,hd⟩ := eventually_atTop.1 hi
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun he => (hi he).elim⟩
  choose d hd using hx
  exact ⟨d,fun k hk => h.mono fun i hi => hd i hi _ (hk i)⟩

def Price (ν : ProbabilityMeasure Config) {I : Type} [DecidableEq I] {k : ℕ → ℕ}
    (a : ∀ i, Head (A i) (P i) (k i) → I) (η : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    Entry.left ν.toMeasure (head (A i) (P i) (k i))
      (observe (block m (layer n) \ block (k i) (P i))) (Label.tag (a i)) ≤ η

def Prepared (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (π : ℕ → Ξ → Config) (g : Ξ → E)
    (ha : ∀ i, A i ⊆ P i) (η : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : E → I)
    (a : ∀ i l, Head (A i) (P i) l → I) (r : ℝ) (hr : 0 < r) (d : ℕ → ℕ),
    (∀ j, MeasurableSet (L ⁻¹' {j})) ∧
    ∀ k : ℕ → ℕ, d ≤ k →
      Strong (A := A) (P := P) (k := k) ρ π g L (fun i => a i (k i)) ∧
      Price (A := A) (P := P) (k := k) ν (fun i => a i (k i)) (13*η) ∧
      ∀ {U : Ultrafilter ℕ} {V : Ultrafilter Index}, (U : Filter ℕ) ≤ atTop →
        (V : Filter Index) ≤ mesh U →
        let B := insertionTable ν ha k (fun i => a i (k i)) hr
        ‖Ultra.vector V Wave.state - B.read V (Ultra.vector V Wave.state)‖ ^ 2 ≤ 15 * η

theorem prepare {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
    {L : E → K → Fin (N+1)} {F : ℕ → Config → K → Fin (N+1)} {b : ℕ → Config → K}
    (hν : IsFreeBoundaryState betaChi ν) (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure)
    (ha : ∀ i, A i ⊆ P i) (he : 0 < η)
    (h : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      Estimate ν (seen (P i)) (seen ↑(P i \ A i)) (seen ↑(layer n \ P i)) (b i) η)
    (hL : ∀ j, MeasurableSet (L ⁻¹' {j}))
    (hm : ∀ i j, MeasurableSet[seen (P i)] (F i ⁻¹' {j}))
    (hF : ∀ j, Square ρ (fun i x => flag j (F i (π i x))) (fun x => flag j (L (g x))))
    (hs : ∀ᶠ i in atTop, (∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen (P i))
        (b i) j x - decode N (F i x j)| ∂ν.toMeasure) ≤ η) :
    Prepared ρ ν π g ha η := by
  let I := K → Fin (N+1)
  let r := η / ((Fintype.card I : ℝ) + 1)
  have hr : 0 < r := div_pos he (by positivity)
  have hn : r * Fintype.card I ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
      (div_mul_cancel₀ η (by positivity : (Fintype.card I : ℝ) + 1 ≠ 0))
  choose a ha' using fun i => Entry.approx_split (ν := ν.toMeasure) (ha i) (hm i)
  have hf (i : ℕ) : Entry.Face ν.toMeasure (A i) (P i) (F i) (a i) := ha' i
  obtain ⟨d,hd⟩ := strong_select hπ hF hf
  let q (i l : ℕ) := ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    Entry.left ν.toMeasure (head (A i) (P i) l)
      (observe (block m (layer n) \ block l (P i))) (Label.tag (a i l)) ≤ 13*η
  let w (i l : ℕ) := ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ hp : block l (P i) ⊆ block m (layer n),
      ‖vacuumAt (Equator.Plane.sample n) _ -
        Wave.onRegion hp (insertion ν (ha i) l (a i l) r)
          (vacuumAt (Equator.Plane.sample n) _)‖ ^ 2 ≤ 14*η + r * Fintype.card I
  have hh : ∀ᶠ i in atTop, ∀ᶠ l in atTop, q i l ∧ w i l := by
    filter_upwards [h,hs] with i hi hi'
    have hm' : Measurable (F i) :=
      measurable_to_countable' fun j => Entry.Reveal.seen_le _ _ (hm i j)
    exact (Digit.fixed_left hν (ha i) he hi hm' hi' (hf i)).and
      (Digit.sampled hν (ha i) he hi hm' hi' (hf i) hr)
  obtain ⟨D,hD⟩ := threshold hh
  refine ⟨I,inferInstance,inferInstance,L,a,r,hr,d ⊔ D,hL,?_⟩
  intro k hk
  have hk' := hD k (le_trans le_sup_right hk)
  refine ⟨hd k (le_trans le_sup_left hk),hk'.mono fun _ hi => hi.1,?_⟩
  intro U V hU hV T
  refine le_of_tendsto (residual V T.family) ?_
  have hw : ∀ᶠ p in V, ∀ hp : low P k p ⊆ Patch.total p,
      ‖Wave.state.val p - Wave.onRegion hp (T.matrix p) (Wave.state.val p)‖ ^ 2 ≤
        14*η + r * Fintype.card I := by
    apply Filter.Eventually.filter_mono hV
    exact eventually_mesh.mpr ((hk'.filter_mono hU).mono fun _ hi => hi.2)
  filter_upwards [hw,fit hV P k] with p hp hfit
  have hb : low P k p ⊆ Patch.total p := (low_bits hfit.1).trans hfit.2
  rw [T.family_apply hb]
  exact (hp hb).trans (by linarith only [hn])

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
