module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average the cost of the successful vectors using the vacuum
record probabilities for the tail term and their actual masses for
the low ranks. A vacuum null outcome makes no contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open MeasureTheory StatisticalMechanics
open Equator.Prior Equator.Prior.Volume
open Equator.Plane (data sample block)
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {V : ℝ}

abbrev Register (k : ℕ) (Z : Finset Sweep.Site) := UniqueCFT.Entropy.Pattern (block k Z)

def prob (n : ℕ) {k : ℕ} {Z : Finset Sweep.Site} (p : Register k Z) : ℝ :=
  UniqueCFT.Entropy.weight (data (sample n)) p

private theorem average (c : Cut n Z A B T) (V : ℝ) (E : Register k Z → ℝ)
    (hz : ∀ p, prob n p = 0 → E p ≤ 0)
    (hb : ∀ m : Config, prob n (cell k Z m) ≠ 0 →
      E (cell k Z m) ≤ prob n (cell k Z m) * budget n k Z A B T V m) :
    ∑ p, E p ≤ 16 * Real.exp (-V) + error n k A + 16 * (cube n).expect (above n Z A B T V) := by
  let D := (cube n).dens (flat Z)
  let C := budget n k Z A B T V
  have iD : Integrable D haar := integrable ((cube n).continuous_dens _) haar
  obtain ⟨hC,he⟩ := integral_budget c k V
  have iC : Integrable (fun m => D m * C m) haar := integrable hC haar
  rw [← he,← Amplitude.Schmidt.sum_cells (measurable_cell k Z) iC]
  refine Finset.sum_le_sum fun p _ => ?_
  have hw : prob n p = ∫ m in cell k Z ⁻¹' {p}, D m ∂haar := weight_cell c p
  by_cases hp : prob n p = 0
  · refine (hz p hp).trans_eq ?_
    rw [hp] at hw
    have ha := (integral_eq_zero_iff_of_nonneg (fun m => ((cube n).dens_pos (flat Z) m).le)
      iD.integrableOn).mp hw.symm
    refine Eq.symm (integral_eq_zero_of_ae ?_)
    filter_upwards [ha] with m hm
    change D m * C m = 0
    rw [show D m = 0 from hm,zero_mul]
  have hpos : 0 < prob n p := (UniqueCFT.Entropy.weight_nonneg _ p).lt_of_ne (Ne.symm hp)
  apply le_of_mul_le_mul_left _ hpos
  rw [hw,← integral_mul_const,← hw,← integral_const_mul]
  refine setIntegral_mono_on (iD.mul_const _).integrableOn
    (iC.const_mul _).integrableOn (measurable_slot k Z p) fun m hm => ?_
  obtain rfl : cell k Z m = p := hm
  exact (mul_le_mul_of_nonneg_left (hb m hp) ((cube n).dens_pos _ _).le).trans_eq
    (mul_left_comm _ _ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : VonNeumannAlgebra H} {x : Register k Z → H}

def Dominated (F : VonNeumannAlgebra H) (n : ℕ) (A B : Finset Sweep.Site)
    {k : ℕ} {Z : Finset Sweep.Site} (x : Register k Z → H) : Prop :=
  ∀ p, ∃ S : Spectrum F (Fin (Fintype.card (Register k A))), ∀ i,
    S.weights (x p) i ≤ prob n p * reference n k A B p i

private theorem null (h : Dominated F n A B x) (p : Register k Z) (hp : prob n p = 0) :
    x p = 0 := by
  obtain ⟨S,hS⟩ := h p
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hS i
  simp only [hp,zero_mul,Finset.sum_const_zero,Mix.weights_sum] at hsum
  exact norm_eq_zero.mp (by nlinarith only [hsum,norm_nonneg (x p)])

theorem sum (c : Cut n Z A B T) (hf : Factor F) (h : Dominated F n A B x) (hV : 0 ≤ V) :
    ∑ p, Event.entropy F (x p) ≤ (∑ p, ‖x p‖^2) * (9*V + Real.exp (-V)) +
      (16 * Real.exp (-V) + error n k A + 16 * (cube n).expect (above n Z A B T V)) := by
  rw [add_comm (_ * _),← sub_le_iff_le_add,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine average c V _ (fun p hp => ?_) fun m hp => ?_
  · rw [null h p hp,Event.entropy_eq hf]
    simp
  obtain ⟨S,hS⟩ := h (cell k Z m)
  exact sub_le_iff_le_add'.mpr
    ((record c hp hV).pay hf S (UniqueCFT.Entropy.weight_nonneg _ _) hS hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
