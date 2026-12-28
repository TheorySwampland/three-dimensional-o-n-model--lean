module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Solution

/-! The stationary equations on a scale of Banach spaces. Neither the
moving polynomial nor a choice of its order enters these equations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]

/-- At each output weight, any strictly stronger input weight may be
used. The last row has no variable weight. -/
structure Operator.Solves (A : Operator E T) (u : ℝ → E)
    (Z : ∀ r, ℝ → T r) (b : ℝ → E) : Prop where
  continuous : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (Z r) (Icc 0 1)
  bounded : ∃ B : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Z r t‖ ≤ B
  mem : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Z r t ∈ A.domain r
  table : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
    Z r t = Z r 0 + ∫ v in (0 : ℝ)..t, A.response r s (Z s v) (u v)
  drift : ∀ t ∈ Icc (0 : ℝ) 1,
    b t = b 0 + ∫ v in (0 : ℝ)..t, A.feedback (Z 1 v) (u v)

variable {P : Flow E T} {A : Operator E T} {u v : ℝ → E} {C : ℝ}
    {Z : ∀ r, ℝ → T r} {b : ℝ → E}

theorem Flow.Solution.solves (h : P.Solution A) :
    A.Solves P.velocity (fun r => (P.table r).reference) P.drift.reference := by
  obtain ⟨B, hb⟩ := h.bounded
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨fun r hr => (h.row r hr).continuous_reference,
    ⟨B, fun r hr t ht => (le_add_of_nonneg_left (norm_nonneg _)).trans (hb r hr t ht)⟩,
    fun r hr t ht => (h.along.mem r hr t ht).2, ?_, ?_⟩
  · intro r hr s hs t ht
    rw [(h.row r hr).solution t ht, (h.row r hr).solution 0 h0, intervalIntegral.integral_same,
      add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le ht.1] at hy
    exact congrArg (fun L : E →L[ℝ] T r => L (P.velocity y))
      (h.along.table r hr s hs y ⟨hy.1, hy.2.trans ht.2⟩).2
  intro t ht
  rw [h.drift.solution t ht, h.drift.solution 0 h0, intervalIntegral.integral_same, add_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le ht.1] at hy
  exact congrArg (fun L : E →L[ℝ] E => L (P.velocity y))
    (h.along.drift y ⟨hy.1, hy.2.trans ht.2⟩).2

theorem Operator.Solves.response (h : A.Solves u Z b) (hA : A.Bounds C)
    {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioo 0 r) :
    ContinuousOn (fun y => A.response r s (Z s y)) (Icc 0 1) := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
  exact fun t ht => (hA.table r hr s hs _ (h.mem s hs' t ht)).1.continuousAt.comp_continuousWithinAt
    (h.continuous s hs' t ht)

theorem Operator.Solves.feedback (h : A.Solves u Z b) (hA : A.Bounds C) :
    ContinuousOn (fun y => A.feedback (Z 1 y)) (Icc 0 1) := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  exact fun t ht => (hA.drift _ (h.mem 1 h1 t ht)).1.continuousAt.comp_continuousWithinAt
    (h.continuous 1 h1 t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
