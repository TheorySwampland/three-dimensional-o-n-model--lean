module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Extraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The internal coefficient of an arbitrary bounded quantum matrix is
magnetic after conditioning on the far record. First separate the two
outer labels, then redraw the inner core. Both errors are integrated in
the original law, so the resulting alphabet need not stay bounded as the
prescribed error tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic

open MeasureTheory Critical Filter UniqueCFT.Entropy
open Loop.Time.Light
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Square)
open Entry (Head Rim head rim observe)
open Redraw (flag)
open Rows (Digits Strong)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

open Recovery.Plane (Transports)
open Recovery.Plane.Footprint (J)
open Multiply.Magnetic (ComplexScalar)
open NonGaussian (betaChi)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open scoped Topology Matrix.Norms.L2Operator

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ν : ProbabilityMeasure Config}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {t : ℕ → ℝ} {V : Ultrafilter Index} {A C B D : Set ℂ}

local notation "Aₛ" => sites t alignedPose A
local notation "Cₛ" => sites t alignedPose C
local notation "Bₛ" => sites t alignedPose B
local notation "Dₛ" => sites t alignedPose D

private theorem tolerance {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 6 * Real.sqrt δ ≤ ε := by
  have ht : 0 < ε/6 := by positivity
  exact ⟨(ε/6)^2,sq_pos_of_pos ht,by rw [Real.sqrt_sq ht.le]; exact le_of_eq (by ring)⟩

private theorem cutoff (m : ℕ) {δ : ℝ} (h : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u * m ≤ δ := by
  let u := δ / ((m:ℝ) + 1)
  have hu : 0 < u := by unfold u; positivity
  exact ⟨u,hu,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hu.le).trans_eq
    (div_mul_cancel₀ δ (by positivity : (m:ℝ)+1 ≠ 0))⟩

set_option maxHeartbeats 1800000 in
theorem coefficient_limit
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    (hj : Tendsto (Prod.fst : Index → ℕ) V atTop)
    (hA : Sweep.Window A) (hC : Sweep.Window C) (hB : Sweep.Window B) (hD : Sweep.Window D)
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D)
    (hsep : Disjoint (closure C) (closure (D \ B))) (k : ℕ → ℕ)
    (htZ : Rows.Digits ρ ν μ π g (fun n => Dₛ n \ Bₛ n) k)
    (hoC : IsOpen C) (hoV : IsOpen (D \ A))
    (htD : Transports ρ ν.toMeasure μ π g
      (fun n => Equator.Plane.Bridge.Bits.table (block (k n) (Dₛ n))) (J μ D))
    (htC : Transports ρ ν.toMeasure μ π g
      (fun n => Equator.Plane.Bridge.Bits.table (block (k n) (Cₛ n))) (J μ C))
    (htV : Transports ρ ν.toMeasure μ π g
      (fun n => Equator.Plane.Bridge.Bits.table (block (k n) (Dₛ n \ Aₛ n))) (J μ (D \ A)))
    (htU : Digits ρ ν μ π g (fun n => Cₛ n \ Aₛ n) k)
    (hx : Rows.Extraction ρ ν π g Aₛ Cₛ k)
    {I : Type} [Fintype I] [DecidableEq I] {L : Field 2 → I}
    (b : ∀ n, Head (Bₛ n) (Dₛ n) (k n) → I)
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hb : Strong (A := Bₛ) (P := Dₛ) (k := k) ρ π g L b) (i j : I)
    (T : ∀ p : Index, Rows.Mat (Rows.low Aₛ k p)) (hT : ∀ p, ‖T p‖ ≤ 1) :
    ComplexScalar ρ μ π g V (fun p σ =>
      let n := p.1
      let q := Sites.table ν (Aₛ n) (Cₛ n) (Bₛ n) (Dₛ n) (k n)
      let a := sites_mono hC hAC t alignedPose n
      let b' := sites_mono hB hCB t alignedPose n
      coefficient (massZ q) q (T p) (Sites.signal a b' (k n) (b n) i)
        (Sites.signal a b' (k n) (b n) j) (rim (Bₛ n) (Dₛ n) (k n) σ)) := by
  have hp := sites_mono hC hAC t alignedPose
  have hq := sites_mono hB hCB t alignedPose
  have hd := sites_mono hD hBD t alignedPose
  let q (n : ℕ) := Sites.table ν (Aₛ n) (Cₛ n) (Bₛ n) (Dₛ n) (k n)
  let orig (n : ℕ) (e : I) := Sites.signal (hp n) (hq n) (k n) (b n) e
  let read (p : Index) := coefficient (massZ (q p.1)) (q p.1) (T p) (orig p.1 i) (orig p.1 j)
  refine ComplexScalar.of_approx r.mesh r.field (fun p =>
    (measurable_of_countable (read p)).comp (Entry.measurable_rim _ _ _)) zero_le_one ?_ ?_
  · intro p σ
    exact norm_coefficient_le_one (p := q p.1) (Sites.table_nonneg ν _) (hT p)
      (Sites.norm_signal_le (hp p.1) (hq p.1) _ (b p.1) i)
      (Sites.norm_signal_le (hp p.1) (hq p.1) _ (b p.1) j) _
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := tolerance hε
  have hcov : D ⊆ C ∪ (D \ A) := fun x h =>
    (Classical.em (x ∈ A)).imp (fun ha' => hAC ha') (fun hn' => ⟨h,hn'⟩)
  obtain ⟨K,H,l,w,c,_,L₂,_,hL₂,hc,_,hw,herr⟩ :=
    Rows.factor_flags (A := Aₛ) (C := Cₛ) (B := Bₛ) (D := Dₛ) (k := k)
      r hν hS ha hl hn hi hd hoC hoV hcov htD htC htV hL hb hδ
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
    exact separated_coefficient r hν hS ha hl hn ht he hi hj hA hC hB hD hAC hCB hBD hsep k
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
      hj.eventually (Sites.tv_price (A := Aₛ) (k := k) hq hd hprice)] with p he' htv
    let n := p.1
    have hs' (e : I) := split_error (hp n) (hq n) (hd n) (k n)
      (l n) (w n) (c e) ν (b n) e (he' e)
    have hsb (e : I) := split_bound (hp n) (hq n) (hd n) (k n) (l n) (w n) (c e) (hc e)
    exact (error_le (A := Aₛ n) (C := Cₛ n) (B := Bₛ n) (D := Dₛ n)
      ν (k n) (b' n) hu (hT p) (g := orig n i) (h := orig n j)
      (g' := split n i) (h' := split n j)
      (Sites.norm_signal_le (hp n) (hq n) (k n) (b n) j)
      (hsb i) (hsb j) (hs' i) (hs' j) htv hcard).trans hδε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
end
