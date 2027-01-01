module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Grid

/-! Read at the terminal width and normalize the interleavings at each insertion degree. -/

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

def sign (k : ℕ) := (-1:ℝ)^k / k.factorial

def evaluate (T : ℕ → G →ₗ[ℝ] U) (P : ℕ → ℕ → G) (k m : ℕ) :=
  sign k • T k (P k m)

def final (t : ℝ) (T : ℕ → G →ₗ[ℝ] U) (P : ℕ → ℕ → G) (n : ℕ) :=
  t^n • splitAt n (evaluate T P)

def coefficient (t : ℝ) (T : ℕ → G →ₗ[ℝ] U) (P : ℕ → ℕ → ℕ → G) (n : ℕ) :=
  splitAt n (fun l a => final t T (P l) a)

structure Preserves (A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L)
    (T : ℕ → G →ₗ[ℝ] U) (S : ℕ → H →ₗ[ℝ] V)
    (B : ℕ → L →ₗ[ℝ] W) (J : U →ₗ[ℝ] V →ₗ[ℝ] W) (n : ℕ) : Prop where
  read : ∀ p q, p+q ≤ n → ∀ x y, B (p+q) (A p q x y) = J (T p x) (S q y)

variable {T : ℕ → G →ₗ[ℝ] U} {S : ℕ → H →ₗ[ℝ] V} {B : ℕ → L →ₗ[ℝ] W}
    {J : U →ₗ[ℝ] V →ₗ[ℝ] W}

theorem Preserves.evaluate_merge (h : Preserves A T S B J n)
    (P : ℕ → ℕ → G) (Q : ℕ → ℕ → H) (hk : k ≤ n) (m : ℕ) :
    evaluate B (merge A P Q) k m =
      splitAt k (fun p q => splitAt m (fun i j => J (evaluate T P p i) (evaluate S Q q j))) := by
  rw [evaluate,merge,← map_smul,sign,normalize,through]
  refine Shuffle.congr fun p q hpq => ?_
  subst k
  rw [map_smul,series,through]
  unfold splitAt
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [h.read p q hk,evaluate,evaluate,map_smul J,LinearMap.smul_apply,map_smul,smul_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
