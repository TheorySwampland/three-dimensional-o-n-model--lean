module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Integral
import Mathlib.Tactic.Linarith

/-! Allow finitely many types of magnetic words and fixed inverse
templates to be selected at arbitrary positions of a growing cut graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Asymptotics Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → Slot}
    {H c K : ℝ} {D : ℕ}

/-- A magnetic word at a varying position. Length and all of the last
ring data are uniform, including over the labels of the template. -/
def Ordinary (l : Filter ι) (a : ι → ℝ) (F : ι → Slot) (H c : ℝ) (D : ℕ) : Prop :=
  ∃ (t : ι → Table) (z : ι → ℝ) (L B W : ℝ),
    Marker.Word l a D t z L B W c ∧ L * log (2*B*(1+W)) ≤ H ∧
    ∀ᶠ s in l, magnetic (t s) (z s) (2*B) = F s

theorem Transfer.congr {G : ι → Slot} (h : Transfer l a F H c D)
    (he : ∀ᶠ s in l, F s = G s) : Transfer l a G H c D := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m
    filter_upwards [h.control.bounded m, he] with s hs hu
    rwa [← hu]
  · intro R
    filter_upwards [h.control.accuracy R] with m hm
    filter_upwards [hm, he] with s hs hu
    rwa [← hu]
  filter_upwards [h.stationary, he] with s hs hu
  rwa [← hu]

theorem Ordinary.growth (h : Ordinary l a F H c D) (ha : PositiveScale l a) :
    Growth l a F := by
  obtain ⟨t,z,L,B,W,hw,_,he⟩ := h
  have hg := word_growth ha hw.terminal z
  constructor
  · filter_upwards [hg.zero, he] with s hs hu
    rwa [← hu]
  intro i
  apply (hg.positive i).congr'
  · filter_upwards [he] with s hs
    rw [hs]
  · filter_upwards [he] with s hs
    rw [hs]

theorem Ordinary.transfer (h : Ordinary l a F H c D) (ha : PositiveScale l a) :
    Transfer l a F H c D := by
  obtain ⟨t,z,L,B,W,hw,hH,he⟩ := h
  exact ((magnetic_transfer ha hw).mono ha hH le_rfl).congr he

/-- Each matrix entry is defined by a single signed integral. -/
def Entry (l : Filter ι) (a : ι → ℝ) (F : ι → Slot) (K H c : ℝ) (D : ℕ) : Prop :=
  ∃ A : ι → Average, (∀ᶠ s in l, (A s).Bounded K ∧ (A s).slot K = F s) ∧
    Ordinary (comap Sigma.fst l) (fun x => a x.1) (sample A) H c D

theorem Entry.bounds (h : Entry l a F K H c D) (ha : PositiveScale l a) :
    Growth l a F ∧ Transfer l a F (H+1) c D := by
  obtain ⟨A,hb,ho⟩ := h
  have hs : PositiveScale (comap Sigma.fst l) (fun x : Sample A => a x.1) :=
    ⟨tendsto_comap.eventually ha.pos, ha.zero.comp tendsto_comap⟩
  have hg := ho.growth hs
  exact ⟨integral_growth hb hg, integral_transfer ha hb hg (ho.transfer hs)⟩

/-- The two kinds of factors left after all cuts have been opened.
The finite template size is independent of the visit. -/
def Description (l : Filter ι) (a : ι → ℝ) (F : ι → Slot) (H c : ℝ) (D : ℕ) : Prop :=
  Ordinary l a F H c D ∨
    ∃ (n : ℕ) (T : ι → Template (Fin n)) (i j : ι → Fin n) (K : ℝ), 0 < K ∧
      (∀ᶠ s in l, (T s).Regular K) ∧
      (∀ p q, Entry l a (fun s => (T s).entry K p q) K H c D) ∧
      ∀ᶠ s in l, (T s).slot K (i s) (j s) = F s

theorem Description.transfer (h : Description l a F H c D) (ha : PositiveScale l a) :
    Transfer l a F (H+1+1) c D := by
  rcases h with ho | ⟨n,T,i,j,K,hk,hr,he,hf⟩
  · exact (ho.transfer ha).mono ha (by linarith) le_rfl
  exact (Template.transfer ha hk hr (fun p q => ((he p q).bounds ha).1)
    (fun p q => ((he p q).bounds ha).2) i j).congr hf

theorem transfer_of_finite {β : Type*} [Finite β] (ha : PositiveScale l a) (tag : ι → β)
    (h : ∀ b, Description (l ⊓ principal {s | tag s = b}) a F H c D) :
    Transfer l a F (H+1+1) c D := by
  apply Transfer.combine tag
  intro b
  exact (h b).transfer ⟨ha.pos.filter_mono inf_le_left, ha.zero.mono_left inf_le_left⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
