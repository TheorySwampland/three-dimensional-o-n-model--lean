module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Signal

/-! Choose digit depths where the table records transport. Conditional
label probabilities and their joint masses then have scalar limits. -/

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
open Recovery.Plane.Transport (pulled_le)
open Equator.Plane.Bridge.Bits (table table_le)
open Equator.Contact.Outer.Entry.Reveal (seen digits_sup)
open Equator.Contact.Outer.Entry (Head head rim observe)
open Redraw (flag)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config}
    {g : Ξ → Field 2} {F : ℕ → Config → Field 2} {A : Sites}

theorem transport_digits (r : Realization ρ β μ π g F)
    {B : MeasurableSpace (Field 2)}
    (h : Transports ρ β μ π g (fun n => seen ↑(A n)) B) :
    ∀ᶠ k in depth, Transports ρ β μ π g
      (fun n => table (block (k n) (A n))) B := by
  let _ := instMeasurableSpaceField 2
  let _ := Recovery.Plane.Contact.real_separable μ
  let J : Set.Iic (instMeasurableSpaceField 2) := ⟨B,h.limit⟩
  let L (n l : ℕ) := pulled_le (r.mesh n) (table_le (block l (A n)))
  have hd (n : ℕ) (x : Lp ℝ 2 ρ) :
      Tendsto (fun l => (Recovery.Plane.Transport.record ρ (L n l)).starProjection x) atTop
        (𝓝 ((Recovery.Plane.Transport.record ρ (pulled_le (r.mesh n) (h.le n))).starProjection x)) := by
    refine increasing_projection (L n) _ ?_ ?_ x
    · exact fun _ _ hij => MeasurableSpace.comap_mono
        (Equator.Plane.Bridge.Bits.mono (Equator.Plane.block_mono hij (Finset.Subset.refl _)))
    · rw [← MeasurableSpace.comap_iSup,digits_sup]
  filter_upwards [refine_projection (R := fun n l => Recovery.Plane.Transport.record ρ (L n l))
    (germ_limit r (J := J) h) hd] with k hk
  exact transports r (J := J) (fun n => table_le _) hk

variable {ι : Type*} (r : Realization ρ β μ π g F)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {B P Q R : Sites} {k : ℕ → ℕ} {I J : Type} [DecidableEq I] [DecidableEq J]
    {a : ∀ n, Head (A n) (P n) (k n) → I} {b : ∀ n, Head (B n) (Q n) (k n) → J}
    {L : Field 2 → I} {N : Field 2 → J}

def Tracks (ρ : Measure Ξ) (β : ℕ → Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (A : Sites) : Prop :=
  ∃ D, Transports ρ β μ π g (fun n => seen ↑(A n)) D

def Digits (ρ : Measure Ξ) (β : ℕ → Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (A : Sites) (k : ℕ → ℕ) : Prop :=
  ∃ D, Transports ρ β μ π g (fun n => table (block (k n) (A n))) D

include r in
theorem Tracks.digits (h : Tracks ρ β μ π g A) :
    ∀ᶠ k in depth, Digits ρ β μ π g A k := by
  obtain ⟨D,hd⟩ := h
  filter_upwards [transport_digits r hd] with k hk using ⟨D,hk⟩

include r hj in
theorem Digits.forecast (ht : Digits ρ β μ π g A k) {f h : ι → Config → ℝ}
    (hf : Signal ρ μ π g j V f) (hm : ∀ p, Measurable (h p))
    (hb : ∀ p σ, 0 ≤ h p σ ∧ h p σ ≤ 1)
    (he : ∀ p, (XY.freeState (β (j p))).toMeasure[f p | table (block (k (j p)) (A (j p)))] =ᵐ[(XY.freeState (β (j p))).toMeasure] h p) :
    Signal ρ μ π g j V h := by
  obtain ⟨D,hd⟩ := ht
  exact Multiply.Signal.unit hm hb (Product.Scalar.congr (Product.Scalar.project r hd hj hf.scalar (fun p => hf.mem _ p)) r.mesh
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
  refine Multiply.Signal.unit (fun p => (measurable_of_countable (flag i ∘ a (j p))).comp
    (Entry.measurable_head _ _ _)) (fun p σ => ?_)
    (Multiply.Scalar.of_square (b := fun n σ => flag i (a n (head (A n) (P n) (k n) σ)))
      r.field hj hmem (hs i))
  unfold flag
  split_ifs <;> simp

include r hj in
theorem Strong.mass (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a)
    (ht : Digits ρ β μ π g (fun n => P n \ A n) k) (i : I) :
    Signal ρ μ π g j V (fun p σ =>
      let n := j p
      let u := rim (A n) (P n) (k n) σ
      Clamp.mass (Clamp.kernel (XY.freeState (β n)).toMeasure (head (A n) (P n) (k n)) u)
        (fun x => a n (x,u)) i) := by
  refine ht.forecast r hj (Strong.signal r hj hL hs i) ?_
    (fun p σ => Reset.kernel_label_unit (XY.freeState (β (j p))) _ (a (j p)) _ i)
    (fun p => Reset.kernel_label_forecast (XY.freeState (β (j p))) _ (a (j p)) i)
  intro p
  let n := j p
  exact (measurable_of_countable fun u =>
    Clamp.mass (Clamp.kernel (XY.freeState (β n)).toMeasure (head (A n) (P n) (k n)) u)
      (fun x => a n (x,u)) i).comp (Entry.measurable_rim _ _ _)

variable (ha : ∀ n, A n ⊆ P n) (hb : ∀ n, B n ⊆ Q n) (hd : ∀ n, Disjoint (P n) (Q n))
    (hR : ∀ n, P n ∪ Q n ⊆ R n)

set_option maxHeartbeats 400000 in
include r hj hR in
theorem joint_signal [Fintype I] [Fintype J]
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i})) (hN : ∀ i, MeasurableSet (N ⁻¹' {i}))
    (hs : Strong (A := A) (P := P) (k := k) ρ π g L a)
    (ht : Strong (A := B) (P := Q) (k := k) ρ π g N b)
    (hu : Digits ρ β μ π g (fun n => R n \ (A n ∪ B n)) k)
    (i : I) (l : J) :
    Signal ρ μ π g j V (fun p σ =>
      let n := j p
      Reset.labelProbability (Reset.siteTable (XY.freeState (β n)) (ha n) (hb n) (hd n) (R n) (k n)) (a n) (b n)
        (rim (A n) (P n) (k n) σ) (rim (B n) (Q n) (k n) σ)
        (observe (block (k n) (R n) \ (block (k n) (P n) ∪ block (k n) (Q n))) σ) i l) := by
  refine hu.forecast r hj (Product.Signal.mul (Strong.signal r hj hL hs i) (Strong.signal r hj hN ht l) r.mesh r.field) ?_
    (fun p σ => Reset.labelProbability_unit (XY.freeState (β (j p))) (R := R (j p)) (ha (j p)) (hb (j p)) (hd (j p)) (k (j p))
      (a (j p)) (b (j p)) i l _ _ _)
    (fun p => Reset.labelProbability_forecast (XY.freeState (β (j p))) (ha (j p)) (hb (j p)) (hd (j p)) (hR (j p))
      (k (j p)) (a (j p)) (b (j p)) i l)
  intro p
  let n := j p
  exact measurable_site (A n) (B n) (P n) (Q n) (R n) (k n) (fun u v z =>
    Reset.labelProbability (Reset.siteTable (XY.freeState (β n)) (ha n) (hb n) (hd n) (R n) (k n))
      (a n) (b n) u v z i l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
