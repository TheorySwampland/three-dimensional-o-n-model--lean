module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-! # A common contraction for the first harmonic -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open StatisticalMechanics PhaseDiagram

variable {s R b : ℕ} {c : Site} {Ω S T : Finset Site}

/-- The cost of one step with scale factor b. -/
def cost (b : ℕ) : ℝ := 1/2 * Real.sqrt (1/(b:ℝ))

theorem cost_nonneg (b : ℕ) : 0 ≤ cost b := by unfold cost; positivity

theorem cost_small (hb : 16 ≤ b) : cost b ≤ 1/8 := by
  have hb' : (16:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  have hs : Real.sqrt (1/(b:ℝ)) ≤ 1/4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hb₀).mpr ?_⟩
    linarith
  unfold cost
  linarith

theorem near_disjoint (hr : s < R) (hS : ∀ x ∈ S, ‖x-c‖ ≤ (s:ℝ))
    (hT : ∀ x ∈ T, (R:ℝ) ≤ ‖x-c‖) : Disjoint S T :=
  Finset.disjoint_left.mpr fun x hx hy =>
    (Nat.cast_lt.mpr hr : (s:ℝ) < R).not_ge ((hT x hy).trans (hS x hx))

/-- A fixed contraction, uniform in the volume and in the position
or shape of either endpoint. -/
def Step (b : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ c : Site, ∀ Ω S T : Finset Site,
    (∀ x ∈ S, ‖x-c‖ ≤ (s:ℝ)) → (∀ x ∈ T, ((b*s : ℕ):ℝ) ≤ ‖x-c‖) →
    wire Ω S T ≤ cost b

theorem step (h : SmallCross) : ∃ b : ℕ, 16 ≤ b ∧ Step b := by
  obtain ⟨M,_,hu⟩ := h (1/32) (by norm_num)
  let b := max M 16
  have hb : 16 ≤ b := le_max_right _ _
  refine ⟨b,hb,?_⟩
  intro s hs c Ω S T hS hT
  have hr := lt_mul_of_one_lt_left (by omega : 0 < s) (by omega : 1 < b)
  have ht := hu s (b*s) hs (Nat.mul_le_mul_right s (le_max_left _ _)) c Ω S T hS hT
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have he : (s:ℝ) / ((b*s : ℕ):ℝ) = 1 / (b:ℝ) := by
    rw [Nat.cast_mul]
    field_simp
  rw [he] at ht
  have ha := cost_small hb
  unfold cost at ha ⊢
  refine (wire_le (near_disjoint hr hS hT) ht ?_).trans_eq (by ring)
  linarith only [ha,Real.sqrt_nonneg (1/(b:ℝ))]

theorem cross_of_wire {C : ℝ} (hd : Disjoint S T)
    (h8 : wire Ω S T ≤ 1/8) (h : wire Ω S T ≤ C) :
    Angle.UniformCross Ω S T (4*C) := by
  obtain ⟨_,hu⟩ := Angle.finite_response Ω S T hd
  exact fun t ht => (cross_le_wire hd hu h8 t ht).trans (mul_le_mul_of_nonneg_left h (by norm_num))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
