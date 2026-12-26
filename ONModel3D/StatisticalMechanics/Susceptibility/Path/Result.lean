module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Sum

/-! Transfer of a deterministic route estimate to the Gibbs cost in
disorder/slice (3)–(5) and disorder/gap (8)–(9). Only the endpoints of
the distinguished field enter the paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

/-- Explicit countable representation with common weights for all edge tables. -/
theorem representation (hf : 0 ≤ f) :
    ∃ w : Index A → ℝ, (∀ p, 0 ≤ w p) ∧
      (∀ b, HasSum (fun p => w p * (route A p).line b ^ 2) (Turn.gap A f b)) ∧
      (∀ x, HasSum (fun p => w p * (route A p).legs x) (f x * A.m f x)) ∧
      (∀ x y, HasSum (fun p => w p * ((route A p).visit x * (route A p).visit y))
        (cost A f x y)) := by
  classical
  exact ⟨weight A f, weight_nonneg A f, gap_hasSum A hf, legs_hasSum A hf, visit_hasSum A hf⟩

/-- Apply any polarized estimate on one route and then integrate the two
endpoint and visit contributions with their exact coefficients. -/
theorem polar_le (hf : 0 ≤ f) {ι : Type} [Fintype ι] (b c : ι → E → ℝ) (m : ℝ)
    (L : V → ℝ) (H : V → V → ℝ)
    (h : ∀ P : Route A.u A.v, (∑ d, P.line (b d) * P.line (c d)) / m ≤
      (∑ x, P.legs x * L x) + ∑ x, ∑ y, P.visit x * P.visit y * H x y) :
    (∑ d, Turn.polar A f (b d) (c d)) / m ≤
      (∑ x, f x * A.m f x * L x) + ∑ x, ∑ y, cost A f x y * H x y := by
  classical
  have hs : HasSum (fun p => ∑ d,
      weight A f p * ((route A p).line (b d) * (route A p).line (c d)))
      (∑ d, Turn.polar A f (b d) (c d)) := hasSum_sum fun _ _ => polar_hasSum A hf _ _
  have hl : HasSum (fun p => ∑ x, weight A f p * (route A p).legs x * L x)
      (∑ x, f x * A.m f x * L x) := hasSum_sum fun _ _ => (legs_hasSum A hf _).mul_right _
  have hv : HasSum (fun p => ∑ x, ∑ y,
      weight A f p * ((route A p).visit x * (route A p).visit y) * H x y)
      (∑ x, ∑ y, cost A f x y * H x y) :=
    hasSum_sum fun _ _ => hasSum_sum fun _ _ => (visit_hasSum A hf _ _).mul_right _
  refine hasSum_le (fun p => ?_) (hs.div_const m) (hl.add hv)
  simpa only [← mul_div_assoc, mul_add, Finset.mul_sum, mul_assoc] using
    mul_le_mul_of_nonneg_left (h (route A p)) (weight_nonneg A f p)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
