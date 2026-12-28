module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Record
import Mathlib.Tactic.Linarith

/-! # Conditional information in a mixed record

A single law computes all four log terms. The two wings may overlap
the history. They can be arbitrary disjoint sets of recorded letters.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {B : Finset Tag} {P D A : Finset Entry}

def conditional (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (p : Sample) :=
  likelihood ν X U (D ∪ A) p / likelihood ν X U D p

theorem likelihood_pos (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (F : Finset Entry) (p : Sample) : 0 < likelihood ν X U F p :=
  density_pos ..

theorem conditional_pos (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (p : Sample) : 0 < conditional ν X U D A p :=
  div_pos (likelihood_pos ..) (likelihood_pos ..)

theorem log_conditional (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (p : Sample) :
    Real.log (conditional ν X U D A p) =
      score ν X U (D ∪ A) p - score ν X U D p :=
  Real.log_div (likelihood_pos ..).ne' (likelihood_pos ..).ne'

theorem conditional_integrable (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (B : Finset Tag) :
    Integrable (fun p => Real.log (conditional ν X U D A p)) (law ν X B) := by
  simp only [log_conditional]
  exact (score_integrable ..).sub (score_integrable ..)

private theorem charge_identity (ν : Channel.State) (X : ℝ) (h : Disjoint P A) (D : Finset Entry) :
    (∑ i ∈ P ∪ D, charge ν X i) + (∑ i ∈ D ∪ A, charge ν X i) =
      (∑ i ∈ P ∪ D ∪ A, charge ν X i) + ∑ i ∈ D, charge ν X i := by
  have hi : (P ∪ D) ∩ (D ∪ A) = D := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨hp,ha⟩ => hp.elim (fun h₁ => ha.resolve_right
      (disjoint_left.mp h h₁)) id, fun hd => ⟨.inr hd,.inl hd⟩⟩
  have hu : P ∪ D ∪ (D ∪ A) = P ∪ D ∪ A := by simp [union_assoc]
  have hm := sum_union_inter (s₁ := P ∪ D) (s₂ := D ∪ A) (f := charge ν X)
  rw [hi,hu] at hm
  exact hm.symm

theorem cmi_log (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hp : Inside U P) (hd : Inside U D) (ha : Inside U A)
    (h : Disjoint P A) (hb : (P ∪ D ∪ A).toRight ⊆ B) :
    cmi (H ν X) P D A = ∫ p,
      Real.log (conditional ν X U (P ∪ D) A p / conditional ν X U D A p) ∂law ν X B := by
  have h₁ : P ∪ D ⊆ P ∪ D ∪ A := subset_union_left
  have h₂ : D ∪ A ⊆ P ∪ D ∪ A := union_subset_union subset_union_right (Subset.refl _)
  have h₃ : D ⊆ P ∪ D ∪ A := subset_union_right.trans h₁
  rw [cmi,H_eq X hν (hp.union hd) ((sub_right h₁).trans hb),
    H_eq X hν (hd.union ha) ((sub_right h₂).trans hb), H_eq X hν hd ((sub_right h₃).trans hb),
    H_eq X hν ((hp.union hd).union ha) hb]
  simp only [Real.log_div (conditional_pos ..).ne' (conditional_pos ..).ne', log_conditional]
  have hi := score_integrable ν X U
  have hs (F G : Finset Entry) :
      Integrable (fun p => score ν X U F p - score ν X U G p) (law ν X B) :=
    (hi F B).sub (hi G B)
  rw [integral_sub (hs _ _) (hs _ _),
    integral_sub (hi _ B) (hi _ B), integral_sub (hi _ B) (hi _ B)]
  linarith only [charge_identity ν X h D]

theorem local_cmi (ν : Channel.State) (X : ℝ)
    (hp : Inside U P) (hd : Inside U D) (ha : Inside U A) :
    cmi (localH ν X U) P D A = cmi (H ν X) P D A := by
  rw [cmi, cmi, localH_eq ν X (hp.union hd), localH_eq ν X (hd.union ha),
    localH_eq ν X hd, localH_eq ν X ((hp.union hd).union ha)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
