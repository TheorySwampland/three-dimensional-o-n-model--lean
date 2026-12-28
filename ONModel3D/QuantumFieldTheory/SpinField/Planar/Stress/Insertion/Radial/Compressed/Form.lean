module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

namespace Compressed

/-! Contractivity of the signed dilation form for a small displacement.
The bound is on arbitrary finite magnetic sums. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {u v : Point 2}

variable {ι : Type} [Fintype ι]

def generator (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (u : Point 2)
    (w : Word) : Space G Δ :=
  (-(1/2):ℝ) • Word.D G Δ w + ∑ i, u i • Word.K G Δ i w

theorem special_bound (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (w : ι → Word) (c : ι → ℝ) (i : Fin 3) :
    |⟪combine w c (vector G Δ), combine w c (Word.K G Δ i)⟫_ℝ| ≤
      ⟪combine w c (vector G Δ), combine w c (Word.D G Δ)⟫_ℝ := by
  have he : ⟪combine w c (Word.P G Δ i), combine w c (vector G Δ)⟫_ℝ =
      ⟪combine w c (vector G Δ), combine w c (Word.K G Δ i)⟫_ℝ := by
    rw [inner_combine,inner_combine]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [vector_eq_state,vector_eq_state]
    exact congrArg (_ * ·) (adjoint hc _ (w j).good _ (w k).good i)
  have hm := half_bound hc hb i w c
  rw [real_inner_comm] at he
  rw [inner_add_right,he,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hm
  linarith only [hm]

theorem generator_combine (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (w : ι → Word) (c : ι → ℝ) (u : Point 2) :
    combine w c (generator G Δ u) =
      (-(1/2):ℝ) • combine w c (Word.D G Δ) +
        ∑ i, u i • combine w c (Word.K G Δ i) := by
  simp only [combine,generator,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem generator_nonpos (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : radius u ≤ 1/8) (w : ι → Word) (c : ι → ℝ) :
    ⟪combine w c (vector G Δ), combine w c (generator G Δ u)⟫_ℝ ≤ 0 := by
  let x := combine w c (vector G Δ)
  let d := ⟪x,combine w c (Word.D G Δ)⟫_ℝ
  have hd : 0 ≤ d := dilation_nonneg hc hb w c
  have hm (i : Fin 3) : u i * ⟪x,combine w c (Word.K G Δ i)⟫_ℝ ≤ (1/8:ℝ) * d := by
    have hv : |u i| ≤ radius u := by
      have he : radius u = ‖WithLp.toLp 2 u‖ := by simp [radius,EuclideanSpace.norm_eq]
      rw [he,← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (WithLp.toLp 2 u) i
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hv.trans hu) (special_bound hc hb w c i) (abs_nonneg _) (by norm_num)
  rw [generator_combine,inner_add_right,real_inner_smul_right,inner_sum]
  simp only [real_inner_smul_right]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  dsimp only [d,x] at *
  push_cast at he
  linarith only [hd,he]

end Compressed

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
