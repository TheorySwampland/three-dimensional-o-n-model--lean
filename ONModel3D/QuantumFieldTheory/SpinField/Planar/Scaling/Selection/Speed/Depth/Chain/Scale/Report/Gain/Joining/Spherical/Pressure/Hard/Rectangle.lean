module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrate a product in the common commutative algebra one coordinate
at a time. No measurability on a measure-valued path is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow Filter MeasureTheory
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open QFTInfra.Foundation (Point Config)
open Pressure.Convolution (read lift project Symmetric)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} (M : Model F) {n : ℕ} {s r : ℝ}
    (hs : 0 < s) (T : Table.Map Graph) (hT : Symmetric M r T)

local notation "R" => Convolution.Space M r
local notation "A" => read M r T hT
local notation "z" => lift M hs r

theorem rectangle {E : Fin n → Type} [∀ i, MeasurableSpace (E i)]
    {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (Y : Fin n → N Graph) (v : ∀ i, E i → N Graph)
    (hv : ∀ i, ∀ t : N Graph → ℝ, Tested t → t (Y i) = ∫ x, t (v i x) ∂μ i)
    {G : (∀ i, E i) → ℝ} (hi : Integrable G (Measure.pi μ))
    (w : R)
    (hg : ∀ᵐ x ∂Measure.pi μ, (A) ((∏ i, (z) (v i (x i))) * w) = G x) :
    (A) ((∏ i, (z) (Y i)) * w) = ∫ x, G x ∂Measure.pi μ := by
  induction n generalizing w with
  | zero =>
    have h₀ : (Measure.pi μ) Set.univ = 1 := by simp
    let _ : IsProbabilityMeasure (Measure.pi μ) := ⟨h₀⟩
    obtain ⟨x,hx⟩ := hg.exists
    rw [integral_unique,measureReal_def,h₀,ENNReal.toReal_one,one_smul,
      Subsingleton.elim (default : ∀ i, E i) x,← hx]
    simp only [Fintype.prod_empty]
  | succ n ih =>
    let _ : ∀ i : Fin n, SigmaFinite (μ i.succ) := fun i => inferInstance
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    have ht := hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hi
    have hp := hm.quasiMeasurePreserving.ae hg
    rw [← hm.integral_comp']
    erw [integral_prod _ ht]
    simp_rw [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk] at ht hp ⊢
    have htt := ht.prod_right_ae
    have hpp := Measure.ae_ae_of_ae_prod hp
    simp only [Fin.zero_succAbove] at htt hpp ⊢
    have he := hv 0 _ (Convolution.lift_tested M hs r T hT
      ((∏ i : Fin n, (z) (Y i.succ)) * w))
    rw [Fin.prod_univ_succ,mul_assoc]
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [htt,hpp] with x hx hh
    rw [← mul_assoc,mul_comm ((z) (v 0 x)),mul_assoc]
    refine ih (fun i => Y i.succ) (fun i => v i.succ) (fun i => hv i.succ)
      hx ((z) (v 0 x) * w) ?_
    filter_upwards [hh] with y hy
    rw [Fin.prod_univ_succ,Fin.cons_zero,mul_comm ((z) (v 0 x)),mul_assoc] at hy
    refine Eq.trans (congrArg (fun μ => (A) (μ * ((z) (v 0 x) * w))) ?_) hy
    refine prod_congr rfl fun i _ => ?_
    rw [Fin.cons_succ]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
