module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import Mathlib.Tactic.Abel

/-! Compute the conditional second moment by pairing one true spin difference with the outer report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical

open Finset MeasureTheory
open UniqueCFT.Report (Law Reads)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (Reported reader repeated_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop atSite atSite_inj move_inside)
open Chain.Scale.Report.Gain.Carrier.Tier (sum_inj)
open Chain.Scale.Report.Gain.Temporal (near_support remote_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open StatisticalMechanics (move shift)
open Word.Survey (Sheet innerSheet)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {L n m j N : ℕ} {P : Sensor A 0 L}
    {f : Word A n → ℝ} {e : Site} {ν : ProbabilityMeasure Ω} {κ δ : ℝ}

open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump)
open Critical Stress.Fixed

def source (P : Sensor A 0 L) (e : Site) (f : Word A n → ℝ) (j : ℕ) : Observable :=
  response P f ∘ StatisticalMechanics.shift (width L • (j • e))

theorem source_support (he : ‖e‖ ≤ 1) :
    DependsOn (source P e f j) (box ((n+j+1)*width L) : Set Site) := by
  refine (shift_dependsOn (response_support P f) _).mono (Finset.coe_subset.mpr ?_)
  have h : width L • (j • e) ∈ box (j*width L) := by
    rw [mem_box_norm,Nat.cast_mul,mul_comm]
    exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left (mem_box_norm.mp (axis_mem he j))
      (Nat.cast_nonneg _))
  apply move_inside h
  rw [add_mul,add_mul,one_mul]
  have : L ≤ width L := by unfold width; omega
  omega

theorem source_next (P : Sensor A 0 L) (e : Site) (f : Word A n → ℝ) (j : ℕ) :
    source P e f (j+1) = source P e f j ∘ StatisticalMechanics.shift (width L • e) := by
  funext σ
  refine congrArg (response P f) ?_
  funext i
  simp only [StatisticalMechanics.shift,add_smul,one_smul,smul_add]
  congr 1
  abel

theorem jump_shift (u : Site) (m : ℕ) (X : Observable) :
    jump u m (X ∘ StatisticalMechanics.shift u) = jump u m X ∘ StatisticalMechanics.shift u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [jump,ih,jump]
    rfl

theorem response_stencil (hr : Repeated L P.read) (he : ‖e‖ ≤ 1)
    (hj : j+m+n ≤ N/2) (f : Word A n → ℝ) :
    response P (stencil N e f m j ∘ innerSheet N) =
      jump (width L • e) m (source P e f j) := by
  induction m generalizing j with
  | zero =>
    have h : StatisticalMechanics.move (j • e) (box n) ⊆ box (2*N) := move_inside (axis_mem he j) (by omega)
    have h' : StatisticalMechanics.move (j • e) (box n) ⊆ box (4*N) := move_inside (axis_mem he j) (by omega)
    have hf : stencil N e f 0 j ∘ innerSheet N = f ∘ crop h' := by
      funext y
      simp only [Function.comp_apply,stencil,Function.iterate_zero_apply,sample,dite_eq_left h]
      rfl
    rw [hf]
    exact funext (response_crop hr h' f)
  | succ m ih =>
    funext σ
    rw [stencil_succ,composed_sub,response_sub,ih (j := j+1) (by omega), ih (j := j) (by omega),
      source_next,jump_shift,jump]
    rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Reference.Letters A}

theorem pairing (h : Reported ν q P κ δ) (he : ‖e‖ ≤ 1)
    (hj : j+m+n ≤ N/2) (f : Word A n → ℝ) :
    ∑ y, Reference.entries q (box (4*N)) y * |predict q N (stencil N e f m j) y|^2 =
      ∫ σ, jump (width L • e) m (source P e f j) σ *
        response P (predict q N (stencil N e f m j)) σ ∂ν.toMeasure := by
  rw [energy,response_integral h]
  exact integral_congr_ae (.of_forall fun σ => by
    rw [separate P he hj,response_stencil h.repeated he hj])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical
end
