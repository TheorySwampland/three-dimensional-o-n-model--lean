module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Joint
import Mathlib.Tactic.Linarith

/-! For a fixed finite family the approximating letters need only be controlled on an arbitrarily fine common sequence. No rate of magnetic recovery enters the final probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory Reference Reflect.Readout
open Frontier (Bounded reading bounded_reading moment)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Division (Space Coupled Moments Restores letters center Covers pull restore Close)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}
    {ν : Measure (Space A)} [IsProbabilityMeasure ν] {n : ℕ} {r s ε η C : ℝ}
    {R : I → Set (Point 2)} {X : I → Field 2 → ℝ}
    {T : I → Finset Site} {f : I → (Site → A) → ℝ}

variable [Fintype I]

def Finite (q : Letters A) (n : ℕ) (R : I → Set (Point 2)) (η C : ℝ) : Prop :=
  ∀ (T : I → Finset Site) (f : I → (Site → A) → ℝ),
    (∀ i, (T i : Set Site) ⊆ Division.center n ⁻¹' R i) →
    (∀ i, Reads (T i) (f i)) →
    (∀ i, (∫ y, f i y ∂q.toMeasure) ≤ η) →
    moment q.toMeasure f univ ≤ C

theorem recover (hR : Restores μ U) (hm : Moments μ) (hd : ∀ n, (U n).draw μ = q)
    (hr : ∀ i, Measurable[info (R i)] (X i))
    (hx : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1)
    (he : ∀ i, (∫ ω, X i ω ∂μ.toMeasure) ≤ η/2) (hη : 0 < η)
    (hf : ∃ᶠ n in atTop, Finite q n R η C) :
    moment μ.toMeasure X univ ≤ C := by
  obtain ⟨ν,hν,h⟩ := Division.couple μ U
  have hu i : Bounded (X i) :=
    ⟨(hr i).mono (info_le _) le_rfl,fun x => (hx i x).1,fun x => (hx i x).2⟩
  apply le_of_forall_pos_le_add
  intro b hb
  let N : ℝ := (univ : Finset I).card
  have hN : 0 < N+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  let a := min (η/2) (b/(N+1))
  have ha : 0 < a := lt_min (half_pos hη) (div_pos hb hN)
  have hh (i : I) : Covers (fun n => Division.center n ⁻¹' R i) (R i) :=
    fun _ _ hs => .of_forall fun _ _ hi => hs hi
  obtain ⟨n,hn,hl⟩ := (hf.and_eventually (eventually_all.mpr fun i =>
    restore h hR hm (hh i) (hr i) (hx i) a ha)).exists
  choose T f ht hv hc using hl
  have hg := hn T f ht hv fun i =>
    (rare h (hd n) (hv i) (hu i) (hc i)).trans
      ((add_le_add (he i) (min_le_left _ _)).trans_eq (add_halves η))
  have ha' := (le_div_iff₀ hN).mp (show a ≤ b/(N+1) from min_le_right _ _)
  exact (joint h (hd n) hv hu hc univ).trans (add_le_add hg
    (show N*a ≤ b from by linarith only [ha,ha']))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
