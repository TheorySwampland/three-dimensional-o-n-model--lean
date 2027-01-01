module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Tail

/-! The estimate is uniform in the diagonal vector. The physical
cutoff can depend on the mesh and on the target order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {c : ℝ} {D : Family ℕ X E} {J : ℕ → ℕ}
    {U : Family ℕ X (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable [CompleteSpace K]

theorem arm_bound (hm : ∀ n, ‖m n‖ ≤ (1/2:ℝ)^n*c)
    (hc : Summable (fun n : ℕ => (1/2:ℝ)^n*c))
    (hD : BoundedCoeff l D) (hV : BoundedCoeff l V)
    (N : ℕ) (hJ : (fun t => (1/2:ℝ)^J t) =O[l] fun t => w t ^ N)
    (n i : ℕ) (hi : i ≤ n) :
    (fun z : ℕ × X =>
      let d := D z.1 i (fun _ => z.2)
      let v := V z.1 (n-i) (fun _ => z.2)
      Flow.gather hm hc d v - partial_arm m (J z.1) d v)
      =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n := by
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have h := ((hJ.comp_tendsto ht).mul ((term_uniform hD i).norm_left.mul
    (term_uniform hV (n-i)).norm_left)).const_mul_left (2*c)
  simp only [Function.comp_def,← pow_add,Nat.add_sub_of_le hi] at h
  refine IsBigO.trans (IsBigO.of_bound' (Eventually.of_forall fun z => ?_)) h
  exact (arm_tail hm hc _ _ _).trans (Real.le_norm_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
