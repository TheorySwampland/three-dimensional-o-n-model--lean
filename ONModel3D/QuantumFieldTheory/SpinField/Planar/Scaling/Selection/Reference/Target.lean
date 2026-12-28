module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target.Continuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

/-! Joint tuning including a spatial cutoff at intermediate depth.
First choose the block scale by `Tuning.scale`. At that fixed scale
`schedule` chooses the two induction constants and a common source
interval. Only the prefix needs a two-ended solve for the first
response. The resulting trajectory can be used in `Trajectory.layers`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target

open Filter Tuning Intermediate
open scoped Topology

variable {r C L M K F A u η ε : ℝ} {k m : ℕ}

/-- The hypothesis on available constants is the scale-dependent
conclusion of `Tuning.scale` at the chosen radius. The three prescribed
lower bounds allow for the microscopic estimates. -/
theorem schedule (hc : 0 ≤ C) (hη : 0 < η) (hs : η < 1)
    (hb : ∀ K Z : ℝ, 0 ≤ K → 0 ≤ Z →
      ∃ M ≥ Z, ∀ᶠ ε in 𝓝[>] (0:ℝ), Bounds r K L M u η ε)
    (A₀ : ℝ) {M₀ F₀ : ℝ} (hm : 0 ≤ M₀) (hf : 0 ≤ F₀) :
    ∃ A ≥ A₀, ∃ k : ℕ, 0 < k ∧ 1 ≤ A ∧ u*L ≤ A ∧ u*C^3 ≤ A ∧ 2*A*η^k ≤ η ∧
      ∃ M ≥ M₀, ∃ K ≥ C, M ≤ K ∧ A ≤ K ∧ ∃ F ≥ F₀,
        ∀ᶠ ε in 𝓝[>] (0:ℝ), Bounds r C L M u η ε ∧ Bounds r K L F u η ε := by
  let A := max (max A₀ 1) (max (u*L) (u*C^3))
  have ha := (max_le_iff.mp (le_rfl : max (max A₀ 1) (max (u*L) (u*C^3)) ≤ A))
  obtain ⟨k,hk,he⟩ := fraction A hη hs
  obtain ⟨M,hm',ht⟩ := hb C M₀ hc hm
  let K := max C (max M A)
  have hK : C ≤ K := le_max_left _ _
  obtain ⟨F,hf',hu⟩ := hb K F₀ (hc.trans hK) hf
  exact ⟨A,(max_le_iff.mp ha.1).1,k,hk,(max_le_iff.mp ha.1).2,
    (max_le_iff.mp ha.2).1,(max_le_iff.mp ha.2).2,he,M,hm',K,hK,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),F,hf',ht.and hu⟩

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {s : ∀ i, State (V i)} {g : ∀ i, V i →L[ℝ] V i}

theorem Evolution.trajectory (h : Evolution s g m r C L)
    (b : Bounds r C L M u η ε) (he : 0 < ε) (hu : 0 < u)
    (ha : 1 ≤ A) (hl : u*L ≤ A) (hd : u*C^3 ≤ A) (hk : 2*A*η^k ≤ η)
    (hc : C ≤ K) (hm : M ≤ K) (hA : A ≤ K)
    (hi : ‖(s 0).error‖ ≤ F * size ε u m 0 ^ 2) (hg : (s 0).Parity (g 0))
    (h0 : ‖(s 0).Y-(s 0).y‖ ≤ M * size ε u m 0 ^ 2)
    (hb : ∀ i ≤ m, ‖(s i).B‖ ≤ r ∧ ‖(s i).B‖ ≤ C * (η^2)^i)
    (hy : ∀ i ≤ m, ‖(s i).y‖ ≤ (C-1) * size ε u m i)
    (hp : ∀ i ≤ stop k m, ‖(s i).v - (s i).y‖ ≤ A * size ε u m i * (η^2)^i) :
    Trajectory s g m r K L F u η ε := by
  have hq (i) : 0 ≤ size ε u m i := mul_nonneg he.le (pow_nonneg hu.le _)
  have hy' (i) (hi : i ≤ m) : ‖(s i).y‖ ≤ C * size ε u m i :=
    (hy i hi).trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hq i))
  refine ⟨hi,hg,fun j hj => ?_,fun _ hj => h.transfer hc hj⟩
  have hh := h.target b h0 hy hj
  have ht := h.continuation b.regular he hu b.decay b.bounded ha hl hd hk hb hy' hp hj
  exact ⟨(hb j hj).1,
    (hb j hj).2.trans (mul_le_mul hc (pow_le_pow_left₀ (sq_nonneg _)
      (sq_le b.decay b.bounded) _) (pow_nonneg (sq_nonneg _) _) (b.regular.trans hc)),
    hh.1.trans (mul_le_mul_of_nonneg_right hc (hq j)),
    hh.2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _)),
    ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (hq j))
      (pow_nonneg b.decay _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
