module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Hankel

/-! Iterated differences of the actual lattice correlation along
the even diagonal step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState translate)
open Stress.Fixed.Gap.Report (Test)

private theorem delta_subsequence (f : ℕ → ℝ) (h r N n : ℕ) :
    (delta h ^ N) (fun j => f (r*j)) n = (delta (r*h)^N) f (r*n) := by
  induction N generalizing n with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ N ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,delta_apply,delta_apply,
      ih,ih,Nat.mul_add]

/-- Uniform real correlation estimates along an even diagonal from
two finitely supported bounded readings on opposite sides. -/
theorem cross_difference {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (q : ℤ) (w : Site)
    {A B : Set Site} (hA : A.Finite) (hB : B.Finite)
    (hleft : ∀ x ∈ A, height i s x ≤ q) (hright : ∀ x ∈ B, q ≤ height i s (w+x))
    {F G : SpinConfiguration 2 → ℝ} {K M : ℝ} (hF : Test F K) (hG : Test G M)
    (hdF : DependsOn F A) (hdG : DependsOn G B) (L h N k : ℕ) :
    let C (j : ℕ) := ∫ σ, F σ * G (translate (w+((2*j:ℕ):ℤ) • step i s) σ) ∂ν.toMeasure
    |(delta h^N) C (N*L+k)| ≤ ((K+M)^2/2) * ((h:ℝ)/(L+1))^N := by
  intro C
  obtain ⟨f,g,hf,hg,hbd,he⟩ := cross_hankel hr i hs q w hA hB hleft hright hF hG hdF hdG
  have hC : C = fun j => ((1/4:ℝ) • (f-g)) (2*j) := by
    funext j
    dsimp only [C]
    rw [he]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [hC,delta_subsequence,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  have hf' := hankel_difference hf (fun j => (hbd j).1) L h N k
  have hg' := hankel_difference hg (fun j => (hbd j).2) L h N k
  linarith only [hf',hg']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
