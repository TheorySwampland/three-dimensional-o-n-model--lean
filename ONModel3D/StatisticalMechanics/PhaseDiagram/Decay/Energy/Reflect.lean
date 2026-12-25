module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Bound

/-! The two reflection forms of `Base` on finite families of points, the form
used for the homogeneous averages in summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

variable {K : Site → ℝ} {m : ℕ}

theorem Base.family (h : Base m K) (v : Side) {I : Type} [Fintype I] (x : I → Site) (c : I → ℝ)
    (n : ℕ) (hx : ∀ s, (m:ℤ) ≤ v.level (x s)) :
    0 ≤ ∑ s, ∑ t, c s * c t * K (v.meet (x s) (x t) + n • v.normal) := by
  have h0 := h.positive v (∑ s, .single (x s) (c s))
    (Above.sum fun s _ => Above.single (hx s) (c s)) n
  rw [form_sum] at h0
  refine h0.trans_eq (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_)
  rw [form_single,mul_assoc]

theorem Base.reflective (h : Base m K) : Reflective m K where
  flip := h.cubic.flip
  perm := h.cubic.perm
  axis I _ x c n hx := by
    refine (h.family .axis x c n hx).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_)
    congr 2
    ext k
    fin_cases k <;> simp [Side.meet,Side.normal]
  diagonal I _ x c n hx := by
    refine (h.family .diagonal x c n hx).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_)
    congr 2
    ext k
    fin_cases k <;> simp [Side.meet,Side.normal]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
