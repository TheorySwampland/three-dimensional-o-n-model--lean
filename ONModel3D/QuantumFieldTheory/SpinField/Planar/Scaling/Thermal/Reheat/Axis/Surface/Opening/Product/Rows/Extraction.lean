module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Represented
import Mathlib.Tactic.Linarith

/-! Screened thermal readings give finite prices at all sufficiently
large digit depths. A countable diagonal choice allows arbitrarily
small target errors at any one of these depths. -/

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
open Equator.Contact.Outer.Entry.Reveal (seen)
open Equator.Contact.Outer.Entry (Head)
open Recovery.Cell (measurable_read)
open Recovery.Strong.Mesh (field)
open Redraw (flag)
open scoped Topology

variable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {π : ℕ → Ξ → Config} {g : Ξ → E} {A P : Sites}

def Extraction (ρ : Measure Ξ) (β : ℕ → Band) (π : ℕ → Ξ → Config)
    (g : Ξ → E) (A P : Sites) (k : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : E → I)
      (a : ∀ n, Head (A n) (P n) (k n) → I),
      (∀ i, MeasurableSet (L ⁻¹' {i})) ∧
      Strong (A := A) (P := P) (k := k) ρ π g L a ∧
      Price (A := A) (P := P) (k := k) β a ε

theorem Prepared.later (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    {ha : ∀ n, A n ⊆ P n} {η : ℝ} (h : Prepared ρ β π g ha η) :
    ∀ᶠ k in depth, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : E → I)
      (a : ∀ n, Head (A n) (P n) (k n) → I),
      (∀ i, MeasurableSet (L ⁻¹' {i})) ∧
      Strong (A := A) (P := P) (k := k) ρ π g L a ∧
      Price (A := A) (P := P) (k := k) β a (13*η) := by
  obtain ⟨I,fi,di,L,a,u,_hu,d,hL,hd⟩ := h
  filter_upwards [depth_ge d] with k hk
  let l := d ⊔ k
  have he : l =ᶠ[atTop] k := hk.mono fun i hi => sup_eq_right.mpr hi
  obtain ⟨hs,hp,_⟩ := hd l le_sup_left
  refine ⟨I,fi,di,L,fun n => a n (k n),hL,?_,?_⟩
  · intro i
    refine ⟨(hs i).fixed,?_,(hs i).limit.congr' ?_⟩
    · intro n
      have hm := ((measurable_of_countable (flag i ∘ a n (k n))).comp
        (Entry.measurable_head _ _ _)).comp (hπ n).measurable
      refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ξ => ?_)
      simp only [flag]
      split_ifs <;> simp
    · filter_upwards [he] with n hn
      rw [hn]
  · unfold Price at hp ⊢
    filter_upwards [he,hp] with n hn hn'
    rwa [← hn]

theorem extraction (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    {ha : ∀ n, A n ⊆ P n} (h : ∀ η : ℝ, 0 < η → η ≤ 1 → Prepared ρ β π g ha η) :
    ∀ᶠ k in depth, Extraction ρ β π g A P k := by
  let δ (m : ℕ) := 1 / ((m:ℝ)+1)
  have hpos (m : ℕ) : 0 < δ m := by unfold δ; positivity
  have hone (m : ℕ) : δ m ≤ 1 := by
    exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hall := eventually_countable_forall.mpr fun m : ℕ =>
    (h (δ m) (hpos m) (hone m)).later hπ
  filter_upwards [hall] with k hk
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < ε/13 by positivity)
  have hw : 13 * δ m ≤ ε := by unfold δ; linarith
  obtain ⟨I,fi,di,L,a,hL,hs,hp⟩ := hk m
  exact ⟨I,fi,di,L,a,hL,hs,hp.mono fun _ hi =>
    hi.mono fun _ hn => hn.mono fun _ hm' => hm'.trans hw⟩

variable {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}

theorem prepared {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ} {A P : Set ℂ}
    (R : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    (hA : Sweep.Window A) (hP : Sweep.Window P) (ho : IsOpen P) (hAP : closure A ⊆ P)
    {J : MeasurableSpace (Field 2)}
    (hD : Transports ρ β μ π g (fun i => seen (sites t ω P i)) J) :
    letI := instMeasurableSpaceField 2
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      Prepared ρ β π g (sites_mono hP (subset_closure.trans hAP) t ω) η := by
  let _ := instMeasurableSpaceField 2
  intro η hη hη'
  have hf := sites_mono hP (subset_closure.trans hAP) t ω
  obtain ⟨D,E,b,c,j,k,hb,hc,h⟩ :=
    Surface.Plane.Arm.Collar.Entry.exterior_estimate hS hR hη hη' ht he ω hω hA hP ho hAP hf
  obtain ⟨N,L,F,hL,hF,hm,hs⟩ :=
    Surface.Plane.Arm.Collar.Entry.score R.mesh R.field hD (Surface.Plane.Arm.Collar.Entry.represented_of_realization R hS hR J)
      ((measurable_read b j).prodMk (measurable_read c k))
      (fun i => (Opening.Block.Distance.measurable hS z a b j i).prodMk
        (Opening.Block.Distance.measurable hS z a c k i)) (Surface.Plane.Arm.Collar.Entry.mark_sample R hb hc j k) hη
  exact prepare R.mesh hf hη h hL hF hm hs

theorem screened {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {A P : Set ℂ}
    (R : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    (hA : Sweep.Window A) (hP : Sweep.Window P) (ho : IsOpen P) (hAP : closure A ⊆ P)
    (hD : Tracks ρ β μ π g (sites t ω P)) :
    ∀ᶠ k in depth, Extraction ρ β π g (sites t ω A) (sites t ω P) k := by
  obtain ⟨J,hJ⟩ := hD
  let _ := instMeasurableSpaceField 2
  exact extraction R.mesh (prepared R hS hR ht he hω hA hP ho hAP hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
