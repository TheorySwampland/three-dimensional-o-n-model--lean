module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Raw
import Mathlib.Tactic.Positivity

/-! A column with its scalar part removed is small even when the input subset is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}


def Singles (H L D₀ : ℝ) (j : ℕ) (X : Finset Site) (z : Reading) :=
  ∀ Y ∈ pieces (lattice H) X, ‖z {Y}‖ ≤ ‖feeAt L D₀ j Y‖

theorem Singles.mono (h : Singles H L D₀ j X z) (hy : Y ⊆ X) :
    Singles H L D₀ j Y z := by
  intro Z hz
  obtain ⟨hp,hh⟩ := mem_filter.mp hz
  exact h _ (mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hp).trans hy),hh⟩)

theorem Singles.raw (h : Singles H L D₀ j X z) :
    ‖gas H z X‖ ≤ Reversal.raw H L D₀ j X := by
  rw [gas,scalars,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun Y hy =>
    h _ (((blocks _).mem_families.mp (split_valid H X).1).1 hy)

theorem Singles.flat (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s) (hH : 0 ≤ H)
    (hw : W ⊆ X) (Y : Finset Site) :
    ‖centeredColumn (gas H z) Y W‖ * Reversal.raw H L D₀ j Y ≤
      (1/4)^j * maximumFee L D₀ ^ X.card := by
  have hm := maximumFee_ge L D₀
  have hu := zero_le_one.trans hm
  by_cases hw' : W = ∅
  · subst W
    simp only [centeredColumn,gas,scalar_empty hH,one_mul,sub_self,norm_zero,zero_mul]
    positivity
  have he := (raw_le (j := j) hc hH (ne_empty_iff_nonempty.mp hw')).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (card_le_card hw)) (by positivity))
  by_cases hy : Y = ∅
  · subst Y
    simp only [centeredColumn,basis,ite_eq_right (Ne.symm hw'),ite_true,mul_one,zero_sub,
      norm_neg,raw_empty hH]
    exact (h.mono hw).raw.trans he
  by_cases hy' : Y = W
  · subst Y
    simpa [centeredColumn,basis,hw'] using he
  simp only [centeredColumn,basis,ite_eq_right hy,ite_eq_right hy',mul_zero,sub_zero,norm_zero,
    zero_mul]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
