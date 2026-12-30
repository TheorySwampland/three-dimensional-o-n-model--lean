module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Paid
import UniqueCFT.Entropy.SSA.Trace

/-! The time-channel test pays for the two angular densities on one active label space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (gluing)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length_alternate pairing ports)
open Filter StatisticalMechanics

set_option synthInstance.maxSize 1024

open Planar.Recovery.Plane.Pressure.Thermal.Joint (openMat rowEquiv colEquiv openMat_relabel four_labels)
open Planar.Recovery.Plane.Balance.Heat.Board.Time (interval)
open Planar.Recovery.Plane.Balance.Joint.Column (Rank)

section

variable (d a b c : ℕ+) (L g n : ℕ)

local notation "D" => surface (alternate d a) (alternate b c) four
local notation "E" => surface (alternate d a) (alternate b c) fourᶜ
local notation "γ" => pairing (alternate d a) (alternate b c)
  (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)

private theorem outer_gram_matched :
    let l := innerLabels d a b c L n
    let B := Strip.Board.Double.layer β (E) n ∘ ports n γ
    Four.outer β d a b c L g n * (Four.outer β d a b c L g n)ᵀ =
      (Time.active B L g).submatrix (l.prodCongr l) (l.prodCongr l) := by
  intro l B
  let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
  let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
  let r := rowEquiv L u
  have h := openMat_relabel u v (Strip.Board.Double.layer β (E) n) L g
  change openMat B L g = (openMat (Strip.Board.Double.layer β (E) n) L g).submatrix r (colEquiv L g u v) at h
  have hB : Time.active B L g = (Time.active (Strip.Board.Double.layer β (E) n) L g).submatrix r r := by
    change openMat B L g * (openMat B L g)ᵀ = _
    rw [h, transpose_submatrix, submatrix_mul_equiv]
    rfl
  rw [hB, submatrix_submatrix, Four.outer_gram]
  change _ = (Time.active (Strip.Board.Double.layer β (E) n) L g).submatrix
    ((l.prodCongr l).trans r) ((l.prodCongr l).trans r)
  rw [four_labels d a b c L n]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1800000 in
theorem time {v : ℝ}
    (h : let A := Strip.Board.Double.layer β (D) n
         let B := Strip.Board.Double.layer β (E) n ∘ ports n γ
         ∃ J : Matrix (Fin L → (D).Ports n 1) (Fin L → (D).Ports n 1) ℝ,
           J.PosDef ∧ Real.sqrt ((Time.active A L g * (J ⊗ₖ J)).trace *
             (Time.active B L g * (J ⊗ₖ J)⁻¹).trace) ≤ v) :
    ∃ J' : Matrix (Optimize.G (Active d L n)) (Optimize.G (Active d L n)) ℝ,
      J'.PosDef ∧ Real.sqrt
        (((Four.inner β d a b c L g n * (Four.inner β d a b c L g n)ᵀ) * J').trace *
          ((Four.outer β d a b c L g n * (Four.outer β d a b c L g n)ᵀ) * J'⁻¹).trace) ≤ v := by
  obtain ⟨J,hJ,hv⟩ := h
  let l := innerLabels d a b c L n
  let e := l.prodCongr l
  let K := J ⊗ₖ J
  refine ⟨K.submatrix e e, (hJ.kronecker hJ).submatrix e.injective, ?_⟩
  rw [Four.inner_gram, outer_gram_matched, inv_submatrix_equiv]
  change Real.sqrt
    (((Time.active (Strip.Board.Double.layer β (D) n) L g).submatrix e e * K.submatrix e e).trace *
      (((Time.active (Strip.Board.Double.layer β (E) n ∘ ports n γ) L g).submatrix e e) * K⁻¹.submatrix e e).trace) ≤ v
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have traceEquiv (M : Matrix ((Fin L → (D).Ports n 1) × (Fin L → (D).Ports n 1))
      ((Fin L → (D).Ports n 1) × (Fin L → (D).Ports n 1)) ℝ) :
      (M.submatrix e e).trace = M.trace :=
    UniqueCFT.Entropy.trace_reindex e.symm M
  rwa [traceEquiv, traceEquiv]

end

section

variable (d a b c : ℕ+) (n : ℕ)

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "D" => surface W H four
local notation "E" => surface W H (fourᶜ)
local notation "γ" => pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)

theorem inner_transfer :
    let i := gluing W H four
    let T := reflected (Strip.Board.Double.layer β (D) n)
    T.PosSemidef ∧ ∀ k : ℕ+, (T^k.val).trace = Periodic.Z β n k (i.step 0) (i.step 1) :=
  ⟨(Strip.Board.Double.transfer_data β (D) n).1, (Strip.Board.Double.transfer_data β (D) n).2.2⟩

theorem outer_transfer :
    let i := gluing W H (fourᶜ)
    let T := reflected (Strip.Board.Double.layer β (E) n ∘ ports n γ)
    T.PosSemidef ∧ ∀ k : ℕ+, (T^k.val).trace = Periodic.Z β n k (i.step 0) (i.step 1) := by
  have h : reflected (Strip.Board.Double.layer β (E) n ∘ ports n γ) = reflected (Strip.Board.Double.layer β (E) n) :=
    (ports n γ).sum_comp (fun p => Strip.Board.Double.layer β (E) n p ⊗ₖ Strip.Board.Double.layer β (E) n p)
  dsimp only
  rw [h]
  exact ⟨(Strip.Board.Double.transfer_data β (E) n).1, (Strip.Board.Double.transfer_data β (E) n).2.2⟩

end

def Paid (n : ℕ) (d a b c : ℕ+) (L g : ℕ) (w : ℝ) : Prop :=
  MatePrice (Stretch.inner β d a b c L g n) (Stretch.outer β d a b c L g n) w

set_option maxHeartbeats 1800000 in
theorem paid (n : ℕ) (d a b c : ℕ+) (L k r : ℕ) {u v w : ℝ}
    (hu : Rank (interval (Strip.Column.Layer.layer β n d (length (alternate b c))) L) u)
    (hv : Rank (interval (Strip.Column.Layer.layer β n a (length (alternate b c))) L) v)
    (hc : let W := alternate d a
          let H := alternate b c
          let D := surface W H four
          let E := surface W H (fourᶜ)
          let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
          let T := reflected (Strip.Board.Double.layer β D n)
          let S := reflected (Strip.Board.Double.layer β E n ∘ ports n γ)
          ∃ z : ℝ, 4 * (T^k).trace^2 * (S^k).trace^2 * ((u*u)*(v*v)) < z ∧
            ‖T‖^r * ‖S‖^r * z^2 ≤ w) :
    Paid β n d a b c L (4*k+r) w := by
  let W := alternate d a
  let H := alternate b c
  let D := surface W H four
  let E := surface W H (fourᶜ)
  let γ := pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)
  let A := Strip.Board.Double.layer β D n
  let B := Strip.Board.Double.layer β E n ∘ ports n γ
  have hp : Matched β n d a (length H) A B := physical β n d a b c
  have hA : (reflected A).PosSemidef := (inner_transfer β d a b c n).1
  have hB : (reflected B).PosSemidef := (outer_transfer β d a b c n).1
  have hw := test β n d a (length H) A B hp hA hB L k r hu hv hc
  unfold Paid MatePrice
  rw [Stretch.inner_gram,Stretch.outer_gram]
  exact time β d a b c L (4*k+r) n hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
