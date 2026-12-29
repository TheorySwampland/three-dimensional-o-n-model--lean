module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Limit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

open scoped ComplexConjugate
open Sweep.Inner (horizontalFlip embed_horizontalFlip)

variable {S : Finset Sweep.Site → ℝ} {q : ℂ → ℂ}
    {A B C A' B' C' : Set ℂ}

theorem reflected_average (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (he : ∀ z, z ∈ A ↔ conj z ∈ B) : average S A = average S B := by
  rw [average_eq_iterated S ha,average_eq_iterated S hb,
    ← integral_inv_eq_self (fun a => ∫ z in cell, S (sites (a,z) B)) orientation]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_displacement_add ht hb a⁻¹ (-Complex.I),← integral_indicator measurableSet_cell,
    ← integral_indicator measurableSet_cell]
  let g (z : ℂ) := cell.indicator (fun u => S (sites (a⁻¹,-Complex.I+u) B)) z
  change _ = ∫ z, g z
  rw [← integral_add_left_eq_self g Complex.I,← Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding (fun z => g (Complex.I + z))]
  apply integral_congr_ae
  filter_upwards [Front.avoid_im 0,Front.avoid_im 1] with z h₀ h₁
  have hc : Complex.I + conj z ∈ cell ↔ z ∈ cell := by
    simp only [mem_cell,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.conj_re,
      Complex.conj_im,zero_add,mem_Ico]
    grind
  change _ = g (Complex.I + conj z)
  unfold g
  by_cases hz : z ∈ cell
  · rw [indicator_of_mem hz,indicator_of_mem (hc.mpr hz),neg_add_cancel_left]
    refine (hφ (sites (a,z) A)).symm.trans (congrArg S ?_)
    ext j
    obtain ⟨i,rfl⟩ := horizontalFlip.surjective j
    rw [Finset.mem_map,mem_sites hb.bounded]
    simp only [Equiv.toEmbedding_apply,horizontalFlip.injective.eq_iff,exists_eq_right,
      mem_sites ha.bounded,he,position,rotation_apply,embed_horizontalFlip,
      Circle.coe_inv_eq_conj,map_mul,map_add]
  rw [indicator_of_notMem hz,indicator_of_notMem (mt hc.mp hz)]

theorem reflected_window (ha : Sweep.Window A) :
    Sweep.Window ((fun z : ℂ => conj z) ⁻¹' A) := by
  refine ⟨ha.measurable.preimage Complex.conjLIE.continuous.measurable,?_⟩
  obtain ⟨M,hM⟩ := ha.bounded.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨M,fun z hz => by simpa using hM (conj z) hz⟩

theorem motion_average (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S)
    (hq : ∃ (v : ℂ) (a : Circle), ∀ z, q z = v + rotation a (conj z))
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (he : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ↔ q z ∈ B) :
    average S A = average S B := by
  obtain ⟨v,a,hq⟩ := hq
  let t (z : ℂ) := conj v + rotation a⁻¹ z
  have h : Front.Rigid t := ⟨conj v,a⁻¹,fun _ => rfl⟩
  refine (h.average ht (reflected_window hb) ha ?_).trans
    (reflected_average hφ ht (reflected_window hb) hb fun _ => Iff.rfl)
  filter_upwards [he] with z hz
  rw [hz,hq,mem_preimage]
  simp only [t,map_add,starRingEnd_self_apply,rotation_apply,map_mul,Circle.coe_inv_eq_conj]

theorem motion_charge (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S)
    (hq : ∃ (v : ℂ) (a : Circle), ∀ z, q z = v + rotation a (conj z))
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hc : Sweep.Window C)
    (ha' : Sweep.Window A') (hb' : Sweep.Window B') (hc' : Sweep.Window C')
    (ea : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ↔ q z ∈ A')
    (eb : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B ↔ q z ∈ B')
    (ec : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ C ↔ q z ∈ C') :
    charge S A B C = charge S A' B' C' := by
  have eab : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ∪ B ↔ q z ∈ A' ∪ B' :=
    (ea.and eb).mono fun _ hz => or_congr hz.1 hz.2
  have ebc : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B ∪ C ↔ q z ∈ B' ∪ C' :=
    (eb.and ec).mono fun _ hz => or_congr hz.1 hz.2
  have eabc : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ A ∪ B ∪ C ↔ q z ∈ A' ∪ B' ∪ C' :=
    (eab.and ec).mono fun _ hz => or_congr hz.1 hz.2
  rw [Slot.charge_eq S ha hb hc,Slot.charge_eq S ha' hb' hc',
    motion_average hφ ht hq (ha.union hb) (ha'.union hb') eab,
    motion_average hφ ht hq (hb.union hc) (hb'.union hc') ebc,
    motion_average hφ ht hq hb hb' eb,
    motion_average hφ ht hq ((ha.union hb).union hc) ((ha'.union hb').union hc') eabc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
