module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Layer
import UniqueCFT.Entropy.SSA.Trace

/-! The time-channel weight acts on the common active labels of the two pillows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance
open Balance.Heat.Board Balance.Heat.Board.Pillow
open Pressure.Thermal.Pillow (alternate four)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

variable (d a b c : ℕ+) (L g n : ℕ)

local notation "D" => surface (alternate d a) (alternate b c) four
local notation "E" => surface (alternate d a) (alternate b c) fourᶜ
local notation "γ" => pairing (alternate d a) (alternate b c)
  (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)

private theorem outer_gram_matched :
    let l := innerLabels d a b c L n
    let B := (E).layer n ∘ ports n γ
    Four.outer d a b c L g n * (Four.outer d a b c L g n)ᵀ =
      (Time.active B L g).submatrix (l.prodCongr l) (l.prodCongr l) := by
  intro l B
  let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
  let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
  let r := rowEquiv L u
  have h := openMat_relabel u v ((E).layer n) L g
  change openMat B L g = (openMat ((E).layer n) L g).submatrix r (colEquiv L g u v) at h
  have hB : Time.active B L g = (Time.active ((E).layer n) L g).submatrix r r := by
    change openMat B L g * (openMat B L g)ᵀ = _
    rw [h, transpose_submatrix, submatrix_mul_equiv]
    rfl
  rw [hB, submatrix_submatrix, Four.outer_gram]
  change _ = (Time.active ((E).layer n) L g).submatrix
    ((l.prodCongr l).trans r) ((l.prodCongr l).trans r)
  rw [four_labels d a b c L n]

theorem time {v : ℝ}
    (h : let A := (D).layer n
         let B := (E).layer n ∘ ports n γ
         ∃ J : Matrix (Fin L → (D).Ports n 1) (Fin L → (D).Ports n 1) ℝ,
           J.PosDef ∧ Real.sqrt ((Time.active A L g * (J ⊗ₖ J)).trace *
             (Time.active B L g * (J ⊗ₖ J)⁻¹).trace) ≤ v) :
    ∃ J' : Matrix (Optimize.G (Active d L n)) (Optimize.G (Active d L n)) ℝ,
      J'.PosDef ∧ Real.sqrt
        (((Four.inner d a b c L g n * (Four.inner d a b c L g n)ᵀ) * J').trace *
          ((Four.outer d a b c L g n * (Four.outer d a b c L g n)ᵀ) * J'⁻¹).trace) ≤ v := by
  obtain ⟨J,hJ,hv⟩ := h
  let l := innerLabels d a b c L n
  let e := l.prodCongr l
  let K := J ⊗ₖ J
  refine ⟨K.submatrix e e, (hJ.kronecker hJ).submatrix e.injective, ?_⟩
  rw [Four.inner_gram, outer_gram_matched, inv_submatrix_equiv]
  change Real.sqrt
    (((Time.active ((D).layer n) L g).submatrix e e * K.submatrix e e).trace *
      (((Time.active ((E).layer n ∘ ports n γ) L g).submatrix e e) * K⁻¹.submatrix e e).trace) ≤ v
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have traceEquiv (M : Matrix ((Fin L → (D).Ports n 1) × (Fin L → (D).Ports n 1))
      ((Fin L → (D).Ports n 1) × (Fin L → (D).Ports n 1)) ℝ) :
      (M.submatrix e e).trace = M.trace :=
    UniqueCFT.Entropy.trace_reindex e.symm M
  rwa [traceEquiv, traceEquiv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
