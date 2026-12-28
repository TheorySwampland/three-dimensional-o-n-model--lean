module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reinstating J converts the remote deletion comparison into a bound
on the mean conditional density after J has been removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {v : Observable}

theorem inverse_tilt (ν : ProbabilityMeasure (SpinConfiguration 2)) (hd : Disjoint D J) :
    cut ν (D ∪ J) (fun σ => (tilt J σ)⁻¹) = 1 / cut ν D (tilt J) := by
  apply (eq_div_iff (cut_tilt_pos ν hd).ne').mpr
  rw [← insert_tilt ν hd]
  simp only [inv_mul_cancel₀ (tilt_pos J _).ne', cut_one]

theorem Ratio.upper (h : Ratio ν D K I S v) (hd : Disjoint (D ∪ K) J)
    (ha : ∀ e ∈ J, e.1 ∈ A ∧ target e ∈ A) (hi : Disjoint I A)
    (hc : Controls ν (D ∪ J) K A (1 + δ)) :
    cut ν (D ∪ J) v ≤ 1 + δ := by
  have hd' : Disjoint D J := Disjoint.mono_left Finset.subset_union_left hd
  have hv : DependsOn (fun σ => (tilt J σ)⁻¹) (A : Set Site) :=
    fun _ _ he => congrArg Inv.inv (tilt_depends ha he)
  have hu := hc (fun σ => (tilt J σ)⁻¹) ((continuous_tilt J).inv₀ fun σ => (tilt_pos J σ).ne')
    (fun σ => (inv_pos.mpr (tilt_pos J σ)).le) hv
  have hj : (D ∪ J) ∪ K = (D ∪ K) ∪ J := by
    rw [Finset.union_assoc, Finset.union_comm J, ← Finset.union_assoc]
  rw [hj, inverse_tilt ν hd', inverse_tilt ν hd, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (cut_tilt_pos ν hd') (cut_tilt_pos ν hd), one_mul] at hu
  have he := h.identity (tilt J) (continuous_tilt J) (Exterior.of_support hi (tilt_depends ha))
  simp_rw [mul_comm (tilt J _) (v _)] at he
  rw [insert_tilt ν hd' v] at he
  exact le_of_mul_le_mul_right (he.symm.trans_le hu) (cut_tilt_pos ν hd')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
