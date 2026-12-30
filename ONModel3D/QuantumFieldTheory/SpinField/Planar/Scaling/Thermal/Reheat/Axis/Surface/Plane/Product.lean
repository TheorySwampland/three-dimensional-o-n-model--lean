module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Gram

/-! Products of any fixed finite number of bounded real readings
converge in mean square on their common probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open Recovery.Separation.Transfer (Square)

variable {Ξ : Type*} [MeasurableSpace Ξ]

structure BoundedSquare (ρ : Measure Ξ) (P : ℕ → Ξ → ℝ) (p : Ξ → ℝ) : Prop where
  square : Square ρ P p
  bound : ∃ c : ℝ, 0 ≤ c ∧ (∀ n x, |P n x| ≤ c) ∧ ∀ x, |p x| ≤ c

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {P Q : ℕ → Ξ → ℝ} {p q : Ξ → ℝ}

theorem BoundedSquare.const (c : ℝ) : BoundedSquare ρ (fun _ _ => c) (fun _ => c) :=
  ⟨⟨memLp_const c,fun _ => memLp_const c,by simp⟩,
    |c|,abs_nonneg _,fun _ _ => le_rfl,fun _ => le_rfl⟩

theorem BoundedSquare.mul (h : BoundedSquare ρ P p) (g : BoundedSquare ρ Q q) :
    BoundedSquare ρ (fun n x => P n x * Q n x) (fun x => p x * q x) := by
  obtain ⟨a,ha,hA,hp⟩ := h.bound
  obtain ⟨b,hb,hB,hq⟩ := g.bound
  have hz (n x) : |P n x * Q n x| ≤ a*b :=
    (abs_mul _ _).trans_le (mul_le_mul (hA n x) (hB n x) (abs_nonneg _) ha)
  have hx (x) : |p x * q x| ≤ a*b :=
    (abs_mul _ _).trans_le (mul_le_mul (hp x) (hq x) (abs_nonneg _) ha)
  have hm (n) : MemLp (fun x => P n x * Q n x) 2 ρ :=
    MemLp.of_bound ((h.square.varying n).aestronglyMeasurable.mul
      (g.square.varying n).aestronglyMeasurable) (a*b)
        (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hz n x))
  have hi : MemLp (fun x => p x * q x) 2 ρ :=
    MemLp.of_bound (h.square.fixed.aestronglyMeasurable.mul g.square.fixed.aestronglyMeasurable)
      (a*b) (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hx x))

  refine ⟨⟨hi,hm,?_⟩,a*b,mul_nonneg ha hb,hz,hx⟩
  have hs := h.square.product g.square
  have ht := hs.2.const_mul (a*b + a*b)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  rw [← integral_const_mul]
  refine integral_mono (((hm n).sub hi).integrable_sq) ((hs.1 n).abs.const_mul _) ?_
  intro x
  dsimp only
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (hz n x) (hx x))) (abs_nonneg _)

theorem BoundedSquare.integral (h : BoundedSquare ρ P p) :
    Tendsto (fun n => ∫ x, P n x ∂ρ) atTop (𝓝 (∫ x, p x ∂ρ)) := by
  simpa only [mul_one] using Recovery.Plane.pairing h.square (BoundedSquare.const 1).square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
