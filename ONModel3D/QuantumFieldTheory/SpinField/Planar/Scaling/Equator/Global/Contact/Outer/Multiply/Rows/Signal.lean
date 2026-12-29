module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Forecast

/-! Transport the actual finite label forecasts. The formulae hold for
all depth sequences for which the corresponding digits transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Critical MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open Entry.Reveal (seen)
open Entry (Head head rim observe)
open Recovery.Plane (Realization Transports)
open Redraw (flag)

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {F : ℕ → Config → Field 2} (r : Realization ρ ν.toMeasure μ π g F)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {A B P Q R : Sites} {k : ℕ → ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
    {a : ∀ n, Head (A n) (P n) (k n) → I} {b : ∀ n, Head (B n) (Q n) (k n) → J}
    {L : Field 2 → I} {N : Field 2 → J}

def Tracks (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (A : Sites) : Prop :=
  ∃ D, Transports ρ ν.toMeasure μ π g (fun n => seen ↑(A n)) D

def Digits (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (A : Sites) (k : ℕ → ℕ) : Prop :=
  ∃ D, Transports ρ ν.toMeasure μ π g (fun n => table (block (k n) (A n))) D

include r in
theorem Tracks.digits (h : Tracks ρ ν μ π g A) :
    ∀ᶠ k in depth, Digits ρ ν μ π g A k := by
  obtain ⟨D,hd⟩ := h
  filter_upwards [transport_digits r hd] with k hk using ⟨D,hk⟩

include r hj in
theorem Digits.forecast (ht : Digits ρ ν μ π g A k) {f h : ι → Config → ℝ}
    (hf : Signal ρ μ π g j V f) (hm : ∀ p, Measurable (h p))
    (hb : ∀ p σ, 0 ≤ h p σ ∧ h p σ ≤ 1)
    (he : ∀ p, ν.toMeasure[f p | table (block (k (j p)) (A (j p)))] =ᵐ[ν.toMeasure] h p) :
    Signal ρ μ π g j V h := by
  obtain ⟨D,hd⟩ := ht
  exact Signal.unit hm hb ((Scalar.project r hd hj hf.scalar (hf.mem _)).congr r.mesh
    (.of_forall he))

omit [IsProbabilityMeasure ρ] in
include r hj in
theorem Strong.signal (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a) (i : I) :
    Signal ρ μ π g j V (fun p σ => flag i (a (j p) (head (A (j p)) (P (j p)) (k (j p)) σ))) := by
  have hm : Measurable (fun φ => flag i (L φ)) :=
    Measurable.ite (hL i) measurable_const measurable_const
  have hmem : MemLp (fun φ => flag i (L φ)) 2 μ.toMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun φ => by
      unfold flag
      split_ifs <;> simp)
  refine Signal.unit (fun p => (measurable_of_countable (flag i ∘ a (j p))).comp
    (Entry.measurable_head _ _ _)) (fun p σ => ?_)
    (Scalar.of_square (b := fun n σ => flag i (a n (head (A n) (P n) (k n) σ)))
      r.field hj hmem (hs i))
  unfold flag
  split_ifs <;> simp

include r hj in
theorem Strong.mass (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a)
    (ht : Digits ρ ν μ π g (fun n => P n \ A n) k) (i : I) :
    Signal ρ μ π g j V (fun p σ =>
      let n := j p
      let u := rim (A n) (P n) (k n) σ
      Clamp.mass (Clamp.kernel ν.toMeasure (head (A n) (P n) (k n)) u)
        (fun x => a n (x,u)) i) := by
  refine ht.forecast r hj (hs.signal r hj hL i) ?_
    (fun p σ => Reset.kernel_label_unit ν _ (a (j p)) _ i)
    (fun p => Reset.kernel_label_forecast ν _ (a (j p)) i)
  intro p
  let n := j p
  exact (measurable_of_countable fun u =>
    Clamp.mass (Clamp.kernel ν.toMeasure (head (A n) (P n) (k n)) u)
      (fun x => a n (x,u)) i).comp (Entry.measurable_rim _ _ _)

variable (ha : ∀ n, A n ⊆ P n) (hb : ∀ n, B n ⊆ Q n) (hd : ∀ n, Disjoint (P n) (Q n))
    (hR : ∀ n, P n ∪ Q n ⊆ R n)

private theorem measurable_site (A B P Q R : Finset Sweep.Site) (k : ℕ)
    (f : Entry.Rim A P k → Entry.Rim B Q k → Reset.SiteExterior P Q R k → ℝ) :
    Measurable (fun σ => f (rim A P k σ) (rim B Q k σ)
      (observe (block k R \ (block k P ∪ block k Q)) σ)) := by
  let l (z : Reset.SiteRecord A B P Q R k) := f z.1.1 z.1.2 z.2
  exact (measurable_of_countable l).comp
    (((Entry.measurable_rim A P k).prodMk (Entry.measurable_rim B Q k)).prodMk
      (Entry.measurable_observe (block k R \ (block k P ∪ block k Q))))

set_option maxHeartbeats 400000 in
include r hj hR in
theorem joint_signal [Fintype I] [Fintype J]
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i})) (hN : ∀ i, MeasurableSet (N ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a)
    (ht : Strong (A := B) (P := Q) (k := k) ρ π g N b)
    (hu : Digits ρ ν μ π g (fun n => R n \ (A n ∪ B n)) k)
    (i : I) (l : J) :
    Signal ρ μ π g j V (fun p σ =>
      let n := j p
      Reset.labelProbability (Reset.siteTable ν (ha n) (hb n) (hd n) (R n) (k n)) (a n) (b n)
        (rim (A n) (P n) (k n) σ) (rim (B n) (Q n) (k n) σ)
        (observe (block (k n) (R n) \ (block (k n) (P n) ∪ block (k n) (Q n))) σ) i l) := by
  refine hu.forecast r hj ((hs.signal r hj hL i).mul (ht.signal r hj hN l) r.mesh r.field) ?_
    (fun p σ => Reset.labelProbability_unit ν (R := R (j p)) (ha (j p)) (hb (j p)) (hd (j p)) (k (j p))
      (a (j p)) (b (j p)) i l _ _ _)
    (fun p => Reset.labelProbability_forecast ν (ha (j p)) (hb (j p)) (hd (j p)) (hR (j p))
      (k (j p)) (a (j p)) (b (j p)) i l)
  intro p
  let n := j p
  exact measurable_site (A n) (B n) (P n) (Q n) (R n) (k n) (fun u v z =>
    Reset.labelProbability (Reset.siteTable ν (ha n) (hb n) (hd n) (R n) (k n))
      (a n) (b n) u v z i l)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
