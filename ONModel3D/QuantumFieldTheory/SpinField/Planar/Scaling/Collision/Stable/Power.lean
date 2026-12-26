module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Limit

/-! Stability for a complex linear combination raised to consecutive
powers. The finite first-order tests converge to divided powers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Filter
open scoped ComplexConjugate

variable {I J : Type} [Fintype J] {F : Data I}

/-- Half-plane stability after inserting repeated copies of a positive
charge with weights in the closed right half-plane. -/
theorem eval_positive (hs : Symmetric F) (hh : HalfPlane (fun _ => True) F)
    (x : J → I) (c : J → ℂ) (hc : ∀ j, 0 ≤ (c j).re) (n : List I) (y : I)
    {k : ℕ} (hk : k = n.length) :
    0 ≤ (eval F x c [] (y :: n) (k+1) * conj (eval F x c [] n k)).re := by
  have ha := Power.limit hs x c 0 [] (y :: n) (k+1) (by simp [hk])
  have hb := Power.limit hs x c 0 [] n k (by simp [hk])
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (ha.mul (Complex.continuous_conj.continuousAt.tendsto.comp hb))
  have h := ge_of_tendsto ht (Eventually.of_forall fun m =>
    (hh (Power.slots x c 0 m) [] n (Power.allowed x c hc 0 m)
      (fun _ _ => trivial) (fun _ _ => trivial) y trivial).2)
  rw [map_div₀, Complex.conj_natCast, div_mul_div_comm, ← Nat.cast_mul,
    Complex.div_natCast_re] at h
  exact (zero_mul _).symm.le.trans
    ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))).mp h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
