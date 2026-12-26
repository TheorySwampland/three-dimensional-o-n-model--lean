module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Correction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Power

/-! The costs in the single-slot estimates, uniform over the logarithmically many layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter Finset Table.Moment Terminal

variable {N : ℕ+} {β A ε b B C α D : ℝ} {i j : Fin N} {ν : MeasureTheory.ProbabilityMeasure
    (SpinConfiguration N)} {R r k n : ℕ} {p : ℤ} {M : Mesh A R r p ε}

theorem layer_count (hα : 0 < α) :
    ∀ᶠ r : ℕ in atTop, ∀ {A ε : ℝ} {R : ℕ} {p : ℤ} (M : Mesh A R r p ε),
      (M.B:ℝ) + 1 ≤ r ∧ M.B * ((r:ℝ)^(-α))^2 ≤ (1:ℝ) := by
  filter_upwards [exp_log (6/Real.log 2) (by norm_num : (0:ℝ) < 1),
    exp_log (6/Real.log 2) (by positivity : 0 < 2*α)] with r h₁ h₂ A ε R p M
  rw [Real.rpow_one] at h₁
  refine ⟨M.number.trans h₁, ?_⟩
  have hu := M.number.trans h₂
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr M.scales.r_pos
  rw [Real.rpow_neg hr.le, inv_pow, ← Real.rpow_mul_natCast hr.le, mul_inv_le_iff₀ (by positivity),
    one_mul, Nat.cast_ofNat, mul_comm α]
  linarith

theorem first_cost (hr : 1 ≤ r) (h : (B+1) / (2*α) ≤ n) (hα : 0 < α) :
    ((r:ℝ)^(-2*α))^(2*n) ≤ ((r:ℝ)^(-α))^(2*n) * (r:ℝ)^(-B-1) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_add (Nat.cast_pos.mpr hr)]
  refine exp_mono hr ?_
  push_cast
  linarith [(div_le_iff₀ (by positivity : 0 < 2*α)).mp h]

theorem far_cost (hr : 1 ≤ r) (D B : ℝ) :
    ((r:ℝ)^D)^(2*1) ≤ ((r:ℝ)^(D + max 0 (B+1)))^(2*1) * (r:ℝ)^(-B-1) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_add (Nat.cast_pos.mpr hr)]
  refine exp_mono hr ?_
  push_cast
  linarith [le_max_left 0 (B+1), le_max_right 0 (B+1)]

theorem Basis.first {E : (SpinConfiguration N → ℝ) → ℝ} (P : Basis M k b)
    (h : Setting β ν i j) (hE : Expectation E) (hC : 0 ≤ C)
    (h₁ : (M.B:ℝ) * ((r:ℝ)^(-α))^2 ≤ 1)
    (hl : ∀ m, Real.sqrt (∑ x ∈ M.S m,
      E ((signalAt i j ν R - P.projected (signalAt i j ν R)) x)^2) ≤ (r:ℝ)^(-α))
    (hf : Real.sqrt (∑ x ∈ zone A R r p True, E (signalAt i j ν R x)^2) ≤ (r:ℝ)^C) :
    First i j ν P E C := by
  constructor
  · rw [P.first_eq h hE, Real.sqrt_le_iff, one_pow]
    let g (x) := E (signalAt i j ν R x - P.projected (signalAt i j ν R) x)^2
    have he (x) (hx : x ∈ zone A R r p False) (hn : g x ≠ 0) : ∃ m, x ∈ M.S m :=
      (M.cover x hx).resolve_left fun hs => hn (by simp [g, P.projected_face _ hs, hE.zero])
    have hc := sum_cover (g := g) (fun _ => sq_nonneg _) he
    simp_rw [sum_coe_sort] at hc
    refine ⟨zero_le_one, hc.trans (le_trans (sum_le_sum fun m _ =>
      (Real.sqrt_le_iff.mp (hl m)).2) ?_)⟩
    simpa using h₁
  · intro T hT
    rw [P.far_eq hE T hT]
    exact hf.trans (exp_mono M.scales.r_pos
      (le_mul_of_one_le_right hC (cast_one (card_pos.mpr hT))))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
