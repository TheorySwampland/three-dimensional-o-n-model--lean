module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single sufficiently fine sequence of digit depths supports
arbitrarily accurate exterior redraws. The finite alphabet may change
when the required accuracy changes. -/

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

variable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure Config}
    {π : ℕ → Ξ → Config} {g : Ξ → E} {A P : Sites}

def Extraction (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (π : ℕ → Ξ → Config)
    (g : Ξ → E) (A P : Sites) (k : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : E → I)
      (a : ∀ n, Head (A n) (P n) (k n) → I),
      (∀ i, MeasurableSet (L ⁻¹' {i})) ∧
      Strong (A := A) (P := P) (k := k) ρ π g L a ∧
      Price (A := A) (P := P) (k := k) ν a ε

theorem Prepared.later (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure)
    {ha : ∀ n, A n ⊆ P n} {η : ℝ} (h : Prepared ρ ν π g ha η) :
    ∀ᶠ k in depth, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : E → I)
      (a : ∀ n, Head (A n) (P n) (k n) → I),
      (∀ i, MeasurableSet (L ⁻¹' {i})) ∧
      Strong (A := A) (P := P) (k := k) ρ π g L a ∧
      Price (A := A) (P := P) (k := k) ν a (13*η) := by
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

theorem extraction (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure)
    {ha : ∀ n, A n ⊆ P n} (h : ∀ η : ℝ, 0 < η → η ≤ 1 → Prepared ρ ν π g ha η) :
    ∀ᶠ k in depth, Extraction ρ ν π g A P k := by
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

open StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Strong.Mesh (field)
open scoped Topology

theorem screened {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {μ : FieldLaw 2} {t : ℕ → ℝ} {A P : Set ℂ}
    (R : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    (hA : Sweep.Window A) (hP : Sweep.Window P) (ho : IsOpen P) (hAP : closure A ⊆ P)
    (hD : Tracks ρ ν μ π g (sites t ω P)) :
    ∀ᶠ k in depth, Extraction ρ ν π g (sites t ω A) (sites t ω P) k := by
  obtain ⟨J,hJ⟩ := hD
  let _ := instMeasurableSpaceField 2
  exact extraction R.mesh (prepared R hν hS ha hlim hμ ht he hω hA hP ho hAP hJ)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
