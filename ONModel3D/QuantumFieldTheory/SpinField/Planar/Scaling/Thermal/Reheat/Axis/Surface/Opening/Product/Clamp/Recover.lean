module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Clamp.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Clamp.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Clamp.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Clamp.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Factor.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Extraction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Recover

/-! The internal coefficient of an arbitrary bounded quantum matrix is
magnetic after conditioning on the far record. First separate the two
outer labels, then redraw the inner core. Both errors are integrated in
the original law, so the resulting alphabet need not stay bounded as the
prescribed error tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Clamp Equator.Contact.Outer.Multiply.Clamp.Inner
open Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
open Equator.Contact.Outer.Multiply.Magnetic (ComplexScalar)
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Plane (block)
open Entry (Head rim)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open Multiply.Rows (Strong)
open Product.Rows (Digits)
open scoped Topology MeasureTheory Matrix.Norms.L2Operator

private theorem tv_price {β : ℕ → Band} {A C B D : Multiply.Rows.Sites} {k : ℕ → ℕ}
    (hCB : ∀ i, C i ⊆ B i) (hBD : ∀ i, B i ⊆ D i)
    {I : Type} [DecidableEq I] {a : ∀ i, Head (A i) (C i) (k i) → I} {η : ℝ}
    (h : Product.Rows.Price (k := k) β a η) :
    ∀ᶠ i in atTop, tvLeft (Sites.table (XY.freeState (β i)) (A i) (C i) (B i) (D i) (k i)) (a i) ≤ η := by
  filter_upwards [h.exterior] with i hi
  rw [Sites.tv_eq_exterior (XY.freeState (β i)) (hCB i) (hBD i) (k i)]
  exact hi _ disjoint_sdiff_self_left

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {β : ℕ → Band}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {t : ℕ → ℝ} {V : Ultrafilter Index} {A C B D : Set ℂ}

local notation "Aₛ" => sites t alignedPose A
local notation "Cₛ" => sites t alignedPose C
local notation "Bₛ" => sites t alignedPose B
local notation "Dₛ" => sites t alignedPose D

set_option maxHeartbeats 1800000 in
theorem coefficient_limit
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    (hj : Tendsto (Prod.fst : Index → ℕ) V atTop)
    (hA : Sweep.Window A) (hC : Sweep.Window C) (hB : Sweep.Window B) (hD : Sweep.Window D)
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hsep : Disjoint (closure C) (closure (D \ B))) (k : ℕ → ℕ)
    (htZ : Product.Rows.Digits ρ β μ π g (fun n => Dₛ n \ Bₛ n) k)
    (hoC : IsOpen C) (hoV : IsOpen (D \ A))
    (htD : Transports ρ β μ π g
      (fun n => Equator.Plane.Bridge.Bits.table (block (k n) (Dₛ n))) (J μ D))
    (htC : Transports ρ β μ π g
      (fun n => Equator.Plane.Bridge.Bits.table (block (k n) (Cₛ n))) (J μ C))
    (htV : Transports ρ β μ π g
      (fun n => Equator.Plane.Bridge.Bits.table (block (k n) (Dₛ n \ Aₛ n))) (J μ (D \ A)))
    (htU : Digits ρ β μ π g (fun n => Cₛ n \ Aₛ n) k)
    (hx : Product.Rows.Extraction ρ β π g Aₛ Cₛ k)
    {I : Type} [Fintype I] [DecidableEq I] {L : Field 2 → I}
    (b : ∀ n, Head (Bₛ n) (Dₛ n) (k n) → I)
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hb : Strong (A := Bₛ) (P := Dₛ) (k := k) ρ π g L b) (i j : I)
    (T : ∀ p : Index, Multiply.Rows.Mat (Multiply.Rows.low Aₛ k p)) (hT : ∀ p, ‖T p‖ ≤ 1) :
    ComplexScalar ρ μ π g V (fun p σ =>
      let n := p.1
      let q := Sites.table (XY.freeState (β n)) (Aₛ n) (Cₛ n) (Bₛ n) (Dₛ n) (k n)
      let a := sites_mono hC hAC t alignedPose n
      let b' := sites_mono hB hCB t alignedPose n
      coefficient (massZ q) q (T p) (Sites.signal a b' (k n) (b n) i)
        (Sites.signal a b' (k n) (b n) j) (rim (Bₛ n) (Dₛ n) (k n) σ)) := by
  have hp := sites_mono hC hAC t alignedPose
  have hq := sites_mono hB hCB t alignedPose
  have hd := sites_mono hD hBD t alignedPose
  let q (n : ℕ) := Sites.table (XY.freeState (β n)) (Aₛ n) (Cₛ n) (Bₛ n) (Dₛ n) (k n)
  let orig (n : ℕ) (e : I) := Sites.signal (hp n) (hq n) (k n) (b n) e
  let read (p : Index) := coefficient (massZ (q p.1)) (q p.1) (T p) (orig p.1 i) (orig p.1 j)
  refine Product.Coefficient.of_approx r.mesh r.field (fun p =>
    (measurable_of_countable (read p)).comp (Entry.measurable_rim _ _ _)) zero_le_one ?_ ?_
  · intro p σ
    exact norm_coefficient_le_one (p := q p.1) (Sites.table_nonneg (XY.freeState (β p.1)) _) (hT p)
      (Sites.norm_signal_le (hp p.1) (hq p.1) _ (b p.1) i)
      (Sites.norm_signal_le (hp p.1) (hq p.1) _ (b p.1) j) _
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := tolerance hε
  have hcov : D ⊆ C ∪ (D \ A) := fun x h =>
    (Classical.em (x ∈ A)).imp (fun ha' => hAC ha') (fun hn' => ⟨h,hn'⟩)
  obtain ⟨K,H,l,w,c,_,L₂,_,hL₂,hc,_,hw,herr⟩ :=
    Product.Rows.factor_flags (A := Aₛ) (C := Cₛ) (B := Bₛ) (D := Dₛ) (k := k)
      r hS hβ hi hd hoC hoV hcov htD htC htV hL hb hδ
  obtain ⟨I',fi,di,L',b',hL',hs,hprice⟩ := hx _ hδ
  obtain ⟨u,hu,hcard⟩ := cutoff (Fintype.card I') hδ
  let split (n : ℕ) (e : I) :=
    splitValue (hp n) (hq n) (hd n) (k n) (l n) (w n) (c e)
  let value (p : Index) :=
    coefficient (massZ (q p.1)) (regularized (q p.1) (b' p.1) u)
      (T p) (split p.1 i) (split p.1 j)
  refine ⟨fun p => value p ∘ rim (Bₛ p.1) (Dₛ p.1) (k p.1),?_,?_,?_⟩
  · let f (e : I) (m : Fin H) (p : Index) := left (hp p.1) (k p.1) (l p.1) (c e) m
    let F (m : Fin H) (p : Index) :=
      right (hp p.1) (hq p.1) (hd p.1) (k p.1) (w p.1) m
    have hf (e : I) (m : Fin H) (p : Index) (x) : ‖f e m p x‖ ≤ 1 :=
      left_bound (hp p.1) (k p.1) (l p.1) (c e) (hc e) m x
    have hF := right_signal (π := π) r.field hj hp hq hd k w hL₂ hw
    exact separated_coefficient r hS hβ ht he hi hj hA hC hB hD hAC hCB hBD hsep k
      htZ (fun p => b' p.1) u T hT (f i) (f j) F F (hf i) (hf j) hF hF
      (scale_signal r hj hp hq hd hL' hs htU ⟨_,htV⟩ hu)
  · intro p
    let f := rim (Bₛ p.1) (Dₛ p.1) (k p.1)
    have hm : Measurable (value p ∘ f) :=
      (measurable_of_countable _).comp (Entry.measurable_rim _ _ _)
    exact MemLp.of_bound hm.aestronglyMeasurable (∑ x, ‖value p x‖) (.of_forall fun σ =>
      Finset.single_le_sum (f := fun x => ‖value p x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (f σ)))
  · filter_upwards [hj.eventually herr,
      hj.eventually (tv_price (A := Aₛ) (k := k) hq hd hprice)] with p he' htv
    let n := p.1
    have hs' (e : I) := split_error (hp n) (hq n) (hd n) (k n)
      (l n) (w n) (c e) (XY.freeState (β n)) (b n) e (he' e)
    have hsb (e : I) := split_bound (hp n) (hq n) (hd n) (k n) (l n) (w n) (c e) (hc e)
    exact (error_le (A := Aₛ n) (C := Cₛ n) (B := Bₛ n) (D := Dₛ n)
      (XY.freeState (β n)) (k n) (b' n) hu (hT p) (g := orig n i) (h := orig n j)
      (g' := split n i) (h' := split n j)
      (Sites.norm_signal_le (hp n) (hq n) (k n) (b n) j)
      (hsb i) (hsb j) (hs' i) (hs' j) htv hcard).trans hδε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient
end
