module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Angle

/-! The three path identities used in the angular window comparison. All
are absolutely convergent sums over the same countable residue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

omit [Fintype V] in
theorem visit_eq (P : Route A.u A.v) (x : V) :
    P.visit x = ∑ e ∈ incident A x, P.count e := by
  rw [Route.visit, incident, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : A.u e = x
  · have hv : A.v e ≠ x := (A.off e).symm.trans_eq hu
    simp [hu, hv]
  · by_cases hv : A.v e = x <;> simp [hu, hv]

variable [DecidableEq E]

theorem visit_hasSum (hf : 0 ≤ f) (x y : V) :
    HasSum (fun p => weight A f p * ((route A p).visit x * (route A p).visit y)) (cost A f x y) := by
  have h : HasSum (fun p => ∑ e ∈ incident A x, ∑ d ∈ incident A y,
      weight A f p * ((route A p).count e * (route A p).count d))
      (∑ e ∈ incident A x, ∑ d ∈ incident A y, edgeCost A f e d) :=
    hasSum_sum fun _ _ => hasSum_sum fun _ _ => count_hasSum A hf _ _
  refine h.congr_fun fun p => ?_
  rw [visit_eq A, visit_eq A, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

/-- Polarized angular response, as an integral over a single oriented path. -/
theorem polar_hasSum (hf : 0 ≤ f) (b c : E → ℝ) :
    HasSum (fun p => weight A f p * ((route A p).line b * (route A p).line c))
      (Turn.polar A f b c) := by
  rw [polar_eq]
  have h : HasSum (fun p => ∑ e, ∑ d,
      b e * c d * (weight A f p * ((route A p).flow e * (route A p).flow d)))
      (∑ e, ∑ d, b e * c d * (combined A f e d true - combined A f e d false)) :=
    hasSum_sum fun _ _ => hasSum_sum fun _ _ => (flow_hasSum A hf _ _).mul_left _
  refine h.congr_fun fun p => ?_
  rw [Route.line, Route.line, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Difference between the two plane costs, as a sum of squared line integrals. -/
theorem gap_hasSum (hf : 0 ≤ f) (b : E → ℝ) :
    HasSum (fun p => weight A f p * (route A p).line b ^ 2) (Turn.gap A f b) := by
  have h := polar_hasSum A hf b b
  rw [Turn.polar_eq, Turn.mixed, Turn.mixed] at h
  rw [Turn.gap, Turn.P_eq, Turn.P_eq]
  simpa only [sq] using h

omit [DecidableEq E] in
theorem gap_nonneg (hf : 0 ≤ f) (b : E → ℝ) : 0 ≤ Turn.gap A f b := by
  classical
  rw [← (gap_hasSum A hf b).tsum_eq]
  exact tsum_nonneg fun p => mul_nonneg (weight_nonneg A f p) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
