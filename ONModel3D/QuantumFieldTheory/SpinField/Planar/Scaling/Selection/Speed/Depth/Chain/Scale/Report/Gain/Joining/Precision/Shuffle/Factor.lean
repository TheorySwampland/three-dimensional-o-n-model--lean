module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reverse

/-! Factor the global reverse series into the actual two local reverse series before testing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H L : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {T : ℕ → G →ₗ[ℝ] U} {S : ℕ → H →ₗ[ℝ] V} {B : ℕ → L →ₗ[ℝ] W}
    {J : U →ₗ[ℝ] V →ₗ[ℝ] W}

theorem Preserves.final_merge (h : Preserves A T S B J n)
    (t : ℝ) (P : ℕ → ℕ → G) (Q : ℕ → ℕ → H) (hk : k ≤ n) :
    final t B (merge A P Q) k = series J (final t T P) (final t S Q) k := by
  have he : splitAt k (evaluate B (merge A P Q)) =
      splitAt k (fun a b => J (splitAt a (evaluate T P)) (splitAt b (evaluate S Q))) := by
    rw [project]
    exact Shuffle.congr fun i j hij => h.evaluate_merge P Q (by omega) j
  rw [final,he]
  unfold series splitAt
  rw [smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hi)
  dsimp only
  rw [final,final,map_smul J,LinearMap.smul_apply,map_smul,smul_smul,
    ← pow_add,Nat.add_sub_of_le hh]
  rfl

theorem Preserves.factor (h : Preserves A T S B J n)
    (t : ℝ) (P : ℕ → ℕ → ℕ → G) (Q : ℕ → ℕ → ℕ → H) (hk : k ≤ n) :
    coefficient t B (union A P Q) k =
      series J (coefficient t T P) (coefficient t S Q) k := by
  unfold coefficient series
  rw [project k J (fun l a => final t T (P l) a) (fun l a => final t S (Q l) a)]
  refine Shuffle.congr fun a b hab => ?_
  have he : final t B (union A P Q a) b =
      splitAt a (fun i j => final t B (merge A (P i) (Q j)) b) := by
    simp only [final,evaluate,union,splitAt,map_sum,smul_sum]
    exact sum_comm
  rw [he]
  exact Shuffle.congr fun i j _ => h.final_merge t (P i) (Q j) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
