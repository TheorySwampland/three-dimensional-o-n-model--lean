module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
public import UniqueCFT.Entropy.SweepCell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Compact supports and coordinate rectangles on the physical plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

def samplePoint (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) : ℂ :=
  Real.exp (-(t i)) • Sweep.embed x

def rectangle (a b : ℂ) : Set ℂ :=
  Complex.equivRealProdCLM ⁻¹' Set.Icc (a.re,a.im) (b.re,b.im)

theorem mem_rectangle {z a b : ℂ} :
    z ∈ rectangle a b ↔ (a.re ≤ z.re ∧ a.im ≤ z.im) ∧ (z.re ≤ b.re ∧ z.im ≤ b.im) := Iff.rfl

theorem compact_rectangle (a b : ℂ) : IsCompact (rectangle a b) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr isCompact_Icc

def At (V : Ultrafilter Index) (t : ℕ → ℝ) (D : Set ℂ) (P : Patch) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ D ∧
    ∀ᶠ p : Index in V, ∀ x ∈ P p.1 p.2.1, samplePoint t p.1 x ∈ K

def InRect (V : Ultrafilter Index) (t : ℕ → ℝ) (D : Set ℂ) (P : Patch) : Prop :=
  ∃ a b : ℂ, rectangle a b ⊆ D ∧
    ∀ᶠ p : Index in V, ∀ x ∈ P p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b

variable {V : Ultrafilter Index} {t : ℕ → ℝ} {D F : Set ℂ} {P : Patch}

theorem InRect.at_set (h : InRect V t D P) : At V t D P := by
  obtain ⟨a,b,hab,hp⟩ := h
  exact ⟨rectangle a b,compact_rectangle a b,hab,hp⟩

theorem At.mono (h : At V t D P) (hd : D ⊆ F) : At V t F P := by
  obtain ⟨K,hK,hd',hp⟩ := h
  exact ⟨K,hK,hd'.trans hd,hp⟩

theorem InRect.mono (h : InRect V t D P) (hd : D ⊆ F) : InRect V t F P := by
  obtain ⟨a,b,hab,hp⟩ := h
  exact ⟨a,b,hab.trans hd,hp⟩

theorem At.framed (h : At V t D P) : Framed V t P := by
  obtain ⟨K,hK,_,hp⟩ := h
  obtain ⟨c,hc⟩ := hK.isBounded.exists_norm_le
  refine ⟨max c 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [hp] with p hP x hx j
  have he := (hc _ (hP x hx)).trans (le_max_left c 1)
  rw [samplePoint,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at he
  fin_cases j
  · simpa using (Complex.abs_re_le_norm (Sweep.embed x)).trans he
  · simpa using (Complex.abs_im_le_norm (Sweep.embed x)).trans he

theorem InRect.framed (h : InRect V t D P) : Framed V t P := h.at_set.framed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
