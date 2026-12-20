module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Cross

/-! For any fixed dyadic patch the number of layers can grow
arbitrarily large. Remove the surface and feature dimension terms
before passing to the limit in the cutoff error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q s n l : ℕ} {β : ℝ} {ρ : ProbabilityMeasure (Pair N)}

private theorem bulk_le {A D x b : ℝ} (hQ : Q = 2^s)
    (h : ∀ k d : ℕ, Q+3 ≤ halfSide k → 2^(k+2) = d*Q →
        (2^(k+2):ℝ) * ((d*d:ℕ):ℝ) * x ≤ A * area k Q +
          (((d*d:ℕ):ℝ) * D + (2^(k+2):ℝ) * ((d*d:ℕ):ℝ) * b)) :
    x ≤ b := by
  by_contra! hx
  let B := A * 24 * (Q+3:ℝ) * (Q:ℝ)^2 + D
  obtain ⟨j,hj⟩ := exists_nat_gt (B / (x-b))
  let k := j+Q+3+s
  let d := 2^(j+Q+3+2)
  have hk : Q+3 ≤ halfSide k :=
    (show Q+3 ≤ k+1 by unfold k; omega).trans Nat.lt_two_pow_self.le
  have hd : 2^(k+2) = d*Q := by
    rw [show k+2 = (j+Q+3+2)+s by unfold k; omega,pow_add,← hQ]
  have hd' : (2:ℝ)^(k+2) = (d:ℝ)*Q := by exact_mod_cast hd
  have hj' : (j:ℝ) < (2:ℝ)^(k+2) := by
    exact_mod_cast (show j ≤ k+2 by unfold k; omega).trans_lt Nat.lt_two_pow_self
  have hbig := (div_lt_iff₀ (sub_pos.mpr hx)).mp (hj.trans hj')
  have hf := h k d hk hd
  have he : A * area k Q + ((d*d:ℕ):ℝ)*D = ((d*d:ℕ):ℝ)*B := by
    unfold area B
    rw [hd',Nat.cast_mul]
    ring
  have hp : 0 < ((d*d:ℕ):ℝ) := by unfold d; positivity
  have hu := mul_lt_mul_of_pos_left hbig hp
  linarith only [hf,he,hu]

theorem SurfaceBound.log_bound (hs : SurfaceBound β ρ) (ht : Stationary ρ) (hQ : Q = 2^s)
    (hβ : 0 < β) (p : Fin n → Coord N Q) (q : Fin l → Coord N Q) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (∫ x, Real.log (insertion β (term β coord p) (term β coord q) t
        (read Q 0 x) (read Q step x)) ∂ρ.toMeasure) ≤ 2*t^2 := by
  filter_upwards [(exponential_positive β coord).perturb (term β coord p) (term β coord q)]
    with t hpos
  obtain ⟨A,hA⟩ := hs.blocks ht (by rw [hQ]; positivity) _
    (continuous_insertion _ _ _ _) (insertion_pos hpos)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨D,hD⟩ := block_bound hβ p q hpos hε
  exact bulk_le (A := A) (D := D) hQ fun k d hk hd => hA k d hk hd _ (hD k d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
