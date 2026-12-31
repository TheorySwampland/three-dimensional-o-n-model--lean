module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Move the exterior of a chart inwards to any admissible
window around the set. Only one separated increment is needed.
The part still depending on the grid is supported on the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Valuation (Grid observed edge four four_sub corrected)
open Refined.Parity (Exact Bounded outside outerInfo Opposite Far Tested single changeAt)
open Refined.Refinement (restrict)
open Corner.Mix (reading)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H}
    {wide : ι → ι → Prop} {p : Grid ι} {f : Finset ι → ℝ}

structure Frame (M : Finset ι → VonNeumannAlgebra H) (S O : Finset ι) : Prop where
  sub : S ⊆ O
  inner : Exact M S
  outer : Exact M Oᶜ
  ring : Exact M (O \ S)ᶜ

def fixed (x Ω : H) (B P Q R : VonNeumannAlgebra H) : ℝ :=
  (mutualInfo x R.commutant P - mutualInfo Ω R.commutant P +
    Corner.Mix.reading P x Ω + Corner.Mix.reading R x Ω - Corner.Mix.reading Q x Ω + Corner.Mix.reading B x Ω) / 2

namespace Frame

variable (h : Frame M S O)
include h

theorem disjoint : Disjoint (O \ S) Oᶜ ∧ Disjoint (O \ S) S ∧ Disjoint Oᶜ S :=
  ⟨(disjoint_compl_right (a := O)).mono_left sdiff_subset,
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj,
    (disjoint_compl_left (a := O)).mono_right h.sub⟩

theorem opposite (m : Parity.Bounded M Ω) :
    Opposite (outside M) (M (O \ S)) (M Oᶜ) (M S) := by
  have hu : S ∪ Oᶜ = (O \ S)ᶜ := by ext; simp only [mem_union,mem_compl,mem_sdiff]; tauto
  have hv : O \ S ∪ Oᶜ = Sᶜ := by
    ext i
    have hs : i ∈ S → i ∈ O := fun hi => h.sub hi
    simp only [mem_union,mem_compl,mem_sdiff]
    tauto
  constructor
  · rw [UniqueCFT.Entropy.PulseWord.Algebra.cap,join_assoc,← m.union,hu,← UniqueCFT.Entropy.PulseWord.Algebra.cap,h.ring,compl_compl]
  · rw [← m.union,sdiff_union_of_subset h.sub,h.outer,compl_compl]
  · rw [UniqueCFT.Entropy.PulseWord.Algebra.cap,← m.union,sdiff_union_of_subset h.sub,← m.union,union_compl,outside]
  rw [UniqueCFT.Entropy.PulseWord.Algebra.cap,← m.union,hv,h.inner.dual]

variable [TopologicalSpace.SeparableSpace H]

theorem exterior (m : Parity.Bounded M Ω) (hx : ‖x‖ = 1)
    (hf : FiniteInfo x (M O).commutant (M S)) :
    (observed M x (O \ S) Oᶜ S).toReal + outerInfo M x S = mutualInfo x (M O).commutant (M S) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.disjoint
  have he : join (outside M) (M Oᶜ) = (M O).commutant := by rw [← h.outer.dual,compl_compl]
  have t : Form.Triple (outside M) (M S) (M Oᶜ) :=
    ⟨m.exterior,m.matrix _,m.matrix _,m.apart _,m.apart _,m.local_comm h₃.symm⟩
  have ha : Apart (M O).commutant (M S) := anti (m.mono h.sub)
  have hd := (Parity.difference hx t (by rw [he]; exact hf.swap hx ha)).2
  rw [he,mutual_swap hx ha.symm,mutual_swap hx (m.apart _).symm] at hd
  rw [m.measured,← (h.opposite m).eq m.vacuum hx (m.test Oᶜ) t (m.triple h₁ h₂ h₃),
    hd,outerInfo,sub_add_cancel]

theorem reduce (t : Tested M x Ω wide f) (hp : ∀ i j, p.separated i j → wide i j)
    (hd : Far wide p Oᶜ S) (hx : FiniteInfo x (M O).commutant (M S))
    (hΩ : FiniteInfo Ω (M O).commutant (M S)) :
    single M x Ω p f S = fixed x Ω (M ∅) (M S) (M (O \ S)) (M O) +
      edge (p.energy (restrict O f)) S / 2 := by
  obtain ⟨h₁,h₂,_⟩ := h.disjoint
  have h₃ := (t.reads (U := O \ S) (A := Oᶜ) (B := S)
    ⟨trivial,h₁,h₂,fun i hi j hj => (hd i hi j hj).1⟩).1.project (p := p)
      (fun i hi j hj => (hd i hi j hj).2)
  have h₄ := (Cap.Restricted.of_tested t (O \ ∅)).edge_trim hp (empty_subset S) h.sub
  rw [sdiff_empty,sdiff_empty] at h₄
  have hh : O \ S ⊆ Sᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have hv : Sᶜ \ (O \ S) = Oᶜ := by
    ext i
    have hs : i ∈ S → i ∈ O := fun hi => h.sub hi
    simp only [mem_compl,mem_sdiff]
    tauto
  have h₅ := Cap.Belt.split (p.energy f - Parity.cost M x Ω) (Subset.refl S) hh
  rw [sdiff_self,show (⊥ : Finset ι) = ∅ from rfl,Valuation.four_zero,hv,h₃,four_sub] at h₅
  have h₆ := h.exterior t.base t.unit hx
  have h₇ := h.exterior t.base t.base.vacuum.unit hΩ
  rw [single,corrected,h₅,h₄,fixed,Pi.sub_apply]
  simp only [four,empty_union,union_sdiff_of_subset h.sub,changeAt,Parity.cost]
  linarith only [h₆,h₇]

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
