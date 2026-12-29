module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Supported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Product
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Uniformize a strict coordinate cut on compact sets and use the
physical strip test to split the compressed product at this cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter UniqueCFT.Entropy Loop.Time.Light Loop.Time.Light.Recover
open Loop.Time.Light.Plane (samplePoint rectangle)
open Loop.Time.Lower.Surface (fixed_test)
open Recovery.Plane.Hole.Rectangle (LineSeparated)
open Rows (patch patch_fit)
open MeasureTheory
open Equator.Plane.Bridge (Config)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {A B D K : Set ℂ} {P Q : Patch}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {M : VonNeumannAlgebra H}

open Recovery.Plane.Hole.Rectangle (coord)
open Loop.Time.Light.Plane (StripTest At nested nested_le)
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace

private theorem sample_coordinate (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) (j : Fin 2) :
    coord (samplePoint t i x) j * Real.exp (t i) = (x j : ℝ) := by
  fin_cases j
  · change (samplePoint t i x).re * Real.exp (t i) = (x 0 : ℝ)
    rw [samplePoint,Complex.smul_re,smul_eq_mul,Sweep.embed_re,Real.exp_neg,
      mul_comm ((Real.exp (t i))⁻¹),mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
  · change (samplePoint t i x).im * Real.exp (t i) = (x 1 : ℝ)
    rw [samplePoint,Complex.smul_im,smul_eq_mul,Sweep.embed_im,Real.exp_neg,
      mul_comm ((Real.exp (t i))⁻¹),mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]

private theorem coordinate_gap (hA : IsCompact A) (hB : IsCompact B)
    {j : Fin 2} (hg : ∀ x ∈ A, ∀ y ∈ B, coord x j < coord y j) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ B, δ ≤ coord y j - coord x j := by
  by_cases h : (A ×ˢ B).Nonempty
  · have hc : Continuous (fun z => coord z j) := by
      fin_cases j
      · exact Complex.continuous_re
      exact Complex.continuous_im
    let f (p : ℂ × ℂ) := coord p.2 j - coord p.1 j
    have hf : Continuous f := (hc.comp continuous_snd).sub (hc.comp continuous_fst)
    obtain ⟨p,hp,hp'⟩ := (hA.prod hB).exists_isMinOn h hf.continuousOn
    exact ⟨f p,sub_pos.mpr (hg _ hp.1 _ hp.2),fun x hx y hy =>
      hp' (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)⟩
  exact ⟨1,zero_lt_one,fun x hx y hy => (h ⟨(x,y),hx,hy⟩).elim⟩

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)}
    {hν : IsFreeBoundaryState betaChi ν} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t U atTop}

private theorem strip_separates (hs : StripTest hν hW ht) (hA : IsCompact A) (hB : IsCompact B)
    {j : Fin 2} (hg : ∀ x ∈ A, ∀ y ∈ B, coord x j < coord y j) :
    Separates (Loop.Time.Light.Plane.realize hν (nested_le U hW) ht) t A B := by
  intro X Y hx hy
  obtain ⟨P,_,⟨Z,hZ,rfl⟩,hP⟩ := hx
  obtain ⟨Q,_,⟨T,hT,rfl⟩,hQ⟩ := hy
  have h₁ : At (nested U W) t A P := ⟨A,hA,Set.Subset.rfl,hP⟩
  have h₂ : At (nested U W) t B Q := ⟨B,hB,Set.Subset.rfl,hQ⟩
  obtain ⟨δ,hδ,he⟩ := coordinate_gap hA hB hg
  have hgap : ∀ᶠ p : Index in nested U W, ∀ x ∈ P p.1 p.2.1, ∀ y ∈ Q p.1 p.2.1,
      δ * Real.exp (t p.1) ≤ 1 * ((y j:ℝ) - (x j:ℝ)) := by
    filter_upwards [hP,hQ] with p hp hq x hx y hy
    have h := mul_le_mul_of_nonneg_right (he _ (hp x hx) _ (hq y hy)) (Real.exp_pos (t p.1)).le
    rw [one_mul]
    rwa [sub_mul,sample_coordinate,sample_coordinate] at h
  obtain ⟨s,hs',hw⟩ := hs h₁.framed h₂.framed (Or.inl rfl) hδ hgap Z T hZ hT
  have hd : ∀ᶠ p : Index in nested U W, Disjoint (P.bits p) (Q.bits p) := by
    filter_upwards [hP,hQ] with p hp hq
    exact Equator.Plane.block_disjoint _ (Finset.disjoint_left.mpr fun x hx hy =>
      (hg _ (hp x hx) _ (hq x hy)).false)
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [pullback_inner,Loop.Time.Light.Plane.realize_observe,Loop.Time.Light.Plane.realize_observe]
  exact (Loop.Time.Light.Plane.tested_product hν (nested_le U hW) ht hs'
    (hZ.commute hT hd) hw h₁.framed hZ x y).1

theorem lines_of_strip (hs : StripTest hν hW ht) :
    Lines (Loop.Time.Light.Plane.realize hν (nested_le U hW) ht) t := by
  rintro A B hA hB ⟨j,z,⟨ha,hb⟩|⟨hb,ha⟩⟩
  · exact strip_separates (hW := hW) hs hA hB (j := j) fun x hx y hy => (ha x hx).trans (hb y hy)
  exact (strip_separates (hW := hW) hs hB hA (j := j) fun y hy x hx => (hb y hy).trans (ha x hx)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
