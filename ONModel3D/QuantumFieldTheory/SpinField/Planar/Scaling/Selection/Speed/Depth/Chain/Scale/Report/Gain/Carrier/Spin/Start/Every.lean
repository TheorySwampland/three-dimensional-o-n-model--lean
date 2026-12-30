module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One bounded layer at every level of the chain. Before the layer has
become an input of the spin chain it is transported without removal;
this costs a power of its radius only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Feedback
open Recovery.Layer.Band.Tree (one combine extent power width_extent)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- A family with one layer. -/
def lone (r : ℕ) (f : Word B r → ℝ) : ∀ l, Word B l → ℝ := Function.update 0 r f

theorem lone_size (p : Letters B) (k r : ℕ) (f : Word B r → ℝ) (l : ℕ) :
    layer_size p k (lone r f) l =
      if l = r then lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure else 0 := by
  split_ifs with h
  · subst h
    unfold layer_size lone
    rw [Function.update_self]
  · unfold layer_size lone
    rw [Function.update_of_ne h,Pi.zero_apply,← Meet.Correction.expand_apply,map_zero]
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),eLpNorm_zero,ENNReal.toReal_zero]

theorem lone_decays {p : Letters B} {k r : ℕ} {d e : ℝ}
    {f : Word B r → ℝ} (he : 0 ≤ e) (hf : ∀ y, |f y| ≤ e) :
    Decays p k d (exp (d*r)*e) (lone r f) := by
  have h₀ : lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure ≤ e := by
    have h₁ : ∀ᵐ w ∂p.toMeasure, ‖((Hilbert.tests p).expand (box r) f) w‖ ≤ e := by
      filter_upwards [Meet.Terminal.evaluate_word p (box r) f] with w hw
      rw [hw,Real.norm_eq_abs]
      exact hf _
    have h₂ := eLpNorm_le_of_ae_bound (p := (k:ℝ≥0∞)) (Lp.aestronglyMeasurable _) h₁
    rw [measure_univ,ENNReal.one_rpow,one_mul] at h₂
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂).trans_eq (ENNReal.toReal_ofReal he)
  have h₁ : (fun l : ℕ => exp (d*(l:ℝ))*layer_size p k (lone r f) l) = fun l => if l = r then
      exp (d*r)*lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure else 0 := by
    funext l
    rw [lone_size]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  have h₂ := hasSum_ite_eq r (exp (d*r)*lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure)
  refine ⟨h₁ ▸ h₂.summable,?_⟩
  rw [h₁,h₂.tsum_eq]
  exact mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le

theorem lone_summed (p : Letters B) (r : ℕ) (f : Word B r → ℝ) :
    summed p (lone r f) = (Hilbert.tests p).expand (box r) f := by
  unfold summed
  rw [tsum_eq_single r fun l hl => ?_]
  · unfold lone
    rw [Function.update_self]
  · unfold lone
    rw [Function.update_of_ne hl,Pi.zero_apply,← Meet.Correction.expand_apply,map_zero]

/-- The first number of levels after which the layer fits into a block. -/
theorem reach_core {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : ∃ j, r ≤ core m j ∧
    (width m:ℝ)^j ≤ 2*(width m:ℝ)*(1+r) := by
  have hb : 1 < width m := by unfold width; omega
  have hex : ∃ j, r ≤ core m j := by
    refine ⟨2*r+1,?_⟩
    have h₁ := width_extent m (2*r)
    have h₂ := Nat.lt_pow_self hb (n := 2*r+1)
    rw [← h₁] at h₂
    change r ≤ extent m (2*r)
    unfold width at h₂
    omega
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  have hw : (1:ℝ) ≤ width m := by exact_mod_cast hb.le
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h,pow_zero]
    have : (0:ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨i,hi⟩ : ∃ i, Nat.find hex = i+1 := ⟨Nat.find hex-1,by omega⟩
    have h₁ := Nat.find_min hex (show i < Nat.find hex by omega)
    rw [hi,pow_succ]
    have h₂ : (width m:ℝ)^i ≤ 2*(1+r) := by
      cases i with
      | zero => rw [pow_zero]; have : (0:ℝ) ≤ r := Nat.cast_nonneg _; linarith
      | succ i =>
        have h₃ := width_extent m i
        have h₄ : extent m i < r := not_le.mp h₁
        have h₅ : width (extent m i) ≤ 2*(1+r) := by unfold width; omega
        rw [h₃] at h₅
        exact_mod_cast h₅
    nlinarith [mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hw)]

variable [Nonempty B]

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] in
theorem restrict_carry (β : Group3 →* Equiv.Perm B) (a : Group3) (r : ℕ) (w : Site → B) :
    (box r).restrict (π := fun _ => B) (carry β a w) = carryWord β a r ((box r).restrict w) := by
  funext e
  change β a (w (Recovery.Letter.Restart.Symmetry.site a.1⁻¹ e.val)) =
    β a (w ((digit a.1 r).symm e).val)
  have h : ((digit a.1 r).symm e).val = (Recovery.Letter.Restart.Symmetry.site a.1).symm e.val := rfl
  rw [h,map_inv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
