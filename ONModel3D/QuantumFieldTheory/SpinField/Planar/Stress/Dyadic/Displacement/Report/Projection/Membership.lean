module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Parity

/-!
# Magnetic polynomial complexity under the three parity projections
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Projection

open Fold
open StatisticalMechanics.PhaseDiagram (rotateConfig)

variable {n : ℕ}

theorem average_factor (j : Fin 2) (hX : Word ν n r X) :
    ∃ b : ℝ, |b| ≤ 1 ∧ Fold.average j X = b • X := by
  obtain ⟨k,_,i,w,_,rfl⟩ := hX
  change ∃ b : ℝ, |b| ≤ 1 ∧ Fold.average j (Fold.word (3*r) i w) = b • Fold.word (3*r) i w
  rw [average_word]
  split
  · exact ⟨1,by norm_num,(one_smul ℝ _).symm⟩
  · exact ⟨0,by norm_num,(zero_smul ℝ _).symm⟩

theorem average_mem (j : Fin 2) (hX : X ∈ polynomial ν n r) :
    Fold.average j X ∈ polynomial ν n r := by
  obtain ⟨k,hk,a,Z,ha,hZ,rfl⟩ := hX
  choose b hb he using fun i => average_factor j (hZ i)
  refine ⟨k,hk, fun i => a i * b i, Z, fun i => ?_, hZ, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb i)).trans (ha i)
  · simp only [Fold.average_sum, Fold.average_smul, he, smul_smul]

theorem flip_field (s : ℕ) (w : Site → ℝ) (i : Fin 2) (σ : SpinConfiguration 2) :
    Signal.field (box s) w i (σ ∘ M) = Signal.field (box s) (w ∘ M) i σ := by
  refine Finset.sum_bij' (fun x _ => M x) (fun x _ => M x)
    (fun _ hx => M_mem.mpr hx) (fun _ hx => M_mem.mpr hx)
    (fun x _ => M_M x) (fun x _ => M_M x) ?_
  intro x _
  simp only [Function.comp_apply, M_M]

theorem flip_word (hX : Word ν n r X) : Word ν n r (Fold.flip X) := by
  obtain ⟨k,hk,i,w,hw,rfl⟩ := hX
  refine ⟨k,hk,i,fun j => w j ∘ M,fun j x hx => hw j _ (M_mem.mpr hx),?_⟩
  funext σ
  simp only [Fold.flip, Finset.prod_apply, flip_field]

theorem flip_mem (hX : X ∈ polynomial ν n r) : Fold.flip X ∈ polynomial ν n r := by
  obtain ⟨k,hk,a,Z,ha,hZ,rfl⟩ := hX
  refine ⟨k,hk,a,fun i => Fold.flip (Z i),ha,fun i => flip_word (hZ i),?_⟩
  simp only [Fold.flip_sum, Fold.flip_smul]

theorem project_mem (hX : X ∈ polynomial ν n r) : Fold.project X ∈ polynomial ν (n+n) r := by
  have ha := average_mem 1 (average_mem 0 hX)
  have hb := Expansion.smul (flip_mem ha) (by norm_num : |(-1:ℝ)| ≤ 1)
  rw [neg_one_smul] at hb
  rw [Fold.project,Fold.skew,sub_eq_add_neg]
  exact Expansion.smul (Expansion.add ha hb) (by norm_num)

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
