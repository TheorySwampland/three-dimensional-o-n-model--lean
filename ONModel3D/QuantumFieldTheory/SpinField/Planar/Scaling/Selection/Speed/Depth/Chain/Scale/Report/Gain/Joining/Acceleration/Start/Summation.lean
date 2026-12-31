module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Collect

/-! The joint series of the moving graph and its read sums to the
original microscopic polynomial, including the constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset
open scoped Classical

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Operation G} {r k m n l : ℕ} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → G}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : H}
    {F : ℕ → H →L[ℝ] ℝ} {f : H →L[ℝ] ℝ} {X : ℕ → H} {t : ℝ}

theorem summation {R : ℕ → Operation G} {L : ℕ → ℕ → ℕ → G →ₗ[ℝ] ℝ}
    (P : ℕ → ℕ → ℕ → ℕ → G)
    (h : ∀ n, (R n).Paired n (L n))
    (hP : ∀ n, ∀ l ≤ n, ∀ k < n, ∀ m, P n l (k+1) m =
      ((m+1:ℕ):ℝ) • (R n).relax k (P n l k (m+1)) +
        ∑ i ∈ range (m+1), (R n).insert k i (P n l k (m-i)))
    (hX : HasSum X x) (hF : HasSum (fun j => t^j • F j) f)
    (hx : Summable fun i => ‖X i‖) (hf : Summable fun j => ‖t^j • F j‖)
    (he : ∀ n a, a ≤ n → F (n-a) (X a) = weightedRead (L n) (P n) t a (n-a)) :
    HasSum (fun n => L n 0 0 (P n n 0 0)) (f x) := by
  refine (pairing hX hF hx hf).congr_fun fun n => ?_
  symm
  refine Eq.trans ?_ ((h n).collect (P n) (hP n) t)
  refine sum_congr rfl fun a ha => ?_
  rw [_root_.smul_apply,smul_eq_mul,he n a (Nat.le_of_lt_succ (mem_range.mp ha))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
