module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Tail
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The obstacle set of two environments with an arbitrary coupling has short paths.
Only the two marginal laws are used, up to a common factor. One threshold serves
both colours, and every smaller threshold may be used, road.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (badRate badRate_pos spreadEnergy)
open scoped Classical InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The constants depend on the phase only. The space of the coupling is arbitrary. -/
theorem exists_sparse (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ ∀ t, 0 < t → t ≤ t₀ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) (past last : Ω → SpinConfiguration N)
        (K : ℝ≥0∞), Measurable past → Measurable last → K ≠ ∞ →
          Q.map past ≤ K • (shade E ν).toMeasure → Q.map last ≤ K • (shade E ν).toMeasure →
            IsSparse Q (fun ω => obstacle β E t (past ω) (last ω)) (3 * K) 6 c := by
  let u₁ : Spin N := ⟨E.p, mem_sphere_zero_iff_norm.mpr E.norm_p⟩
  let u₂ : Spin N := ⟨E.q, mem_sphere_zero_iff_norm.mpr E.norm_q⟩
  have hp0 : 0 < ⟪u₁.val, magnetization ν⟫_ℝ := ha.positive
  have hq0 : 0 < ⟪u₂.val, magnetization ν⟫_ℝ := ha.equal ▸ ha.positive
  obtain ⟨r₁, M₁, c₁, _, _, hc₁, h₁⟩ := exists_phase_rare (E := E) hβ hν hp0
    (amplitude_p_cover E) (625 * spreadEnergy)
  obtain ⟨r₂, M₂, c₂, _, _, hc₂, h₂⟩ := exists_phase_rare (E := E) hβ hν hq0
    (amplitude_q_cover E) (625 * spreadEnergy)
  obtain ⟨n, hn⟩ := exists_nat_ge (686 * badRate / min c₁ c₂)
  let r := max 1 (max n (max r₁ r₂))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrr₁ : r₁ ≤ r + 2 := ((le_max_left r₁ r₂).trans ((le_max_right n _).trans
    (le_max_right 1 _))).trans (Nat.le_add_right _ _)
  have hrr₂ : r₂ ≤ r + 2 := ((le_max_right r₁ r₂).trans ((le_max_right n _).trans
    (le_max_right 1 _))).trans (Nat.le_add_right _ _)
  have hmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  let κ := min c₁ c₂ * ((r + 2 : ℕ) : ℝ)
  have hκ : 686 * badRate ≤ κ := by
    rw [div_le_iff₀ hmin] at hn
    have h3 : (n:ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by
      exact_mod_cast ((le_max_left n _).trans (le_max_right 1 _)).trans (Nat.le_add_right _ _)
    have := mul_le_mul_of_nonneg_left h3 hmin.le
    simp only [κ]
    linarith only [hn, this]
  refine ⟨min (Real.exp (-(M₁ * ((r + 2 : ℕ) : ℝ)))) (Real.exp (-(M₂ * ((r + 2 : ℕ) : ℝ)))),
    pace r, lt_min (Real.exp_pos _) (Real.exp_pos _), pace_pos hr1,
    fun t _ ht {Ω _} Q past last K hm hm' hK h h' => ?_⟩
  have thin {u : Spin N} {M c' : ℝ} (hcc : min c₁ c₂ ≤ c')
      (hle : t ≤ Real.exp (-(M * ((r + 2 : ℕ) : ℝ))))
      (hr : ∀ S : Finset Site, Scalar.Separated (r+2) S →
        (∀ x ∈ Scalar.cells (r+2) S, ∑ y ∈ Scalar.cells (r+2) S, (1 + dist x y)⁻¹ ≤
          625 * spreadEnergy * ((r + 2 : ℕ) : ℝ) ^ 2) →
          (shade E ν).toMeasure.real (lowBoxes β u.val (r+2) S
            (Real.exp (-(M * ((r + 2 : ℕ) : ℝ))))) ≤
              3 * Real.exp (-(c' * S.card * ((r + 2 : ℕ) : ℝ))))
      {f : Ω → SpinConfiguration N} (hf : Measurable f)
      (hle' : Q.map f ≤ K • (shade E ν).toMeasure) :
      IsThin Q (fun ω => {x | height β 0 (amplitude u.val (f ω)) x < t}) (r+2) (3 * K) κ := by
    intro S hS he
    have hsub : {ω | ∀ z ∈ S, ∃ x ∈ {x | height β 0 (amplitude u.val (f ω)) x < t},
        x ∈ move z (box (r+2))} ⊆ f ⁻¹' lowBoxes β u.val (r+2) S
          (Real.exp (-(M * ((r + 2 : ℕ) : ℝ)))) := by
      intro ω hω z hz
      obtain ⟨x, hx, hxz⟩ := hω z hz
      exact ⟨x, hxz, (Set.mem_ofPred_eq.mp hx).trans_le hle⟩
    refine (measure_mono hsub).trans ((Measure.le_map_apply hf.aemeasurable _).trans
      ((hle' _).trans ?_))
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top _ _)]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hr S hS he)) _).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc, mul_comm K]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
    have h4 := mul_le_mul_of_nonneg_right hcc
      (by positivity : (0:ℝ) ≤ S.card * ((r + 2 : ℕ) : ℝ))
    simp only [κ]
    linarith only [h4]
  have hT₁ := thin (u := u₁) (min_le_left _ _) (ht.trans (min_le_left _ _))
    (fun S hS he => h₁ (r+2) hrr₁ S hS he) hm' h'
  have hT₂ := thin (u := u₂) (min_le_right _ _) (ht.trans (min_le_right _ _))
    (fun S hS he => h₂ (r+2) hrr₂ S hS he) hm h
  exact ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK, hT₁.univ_le,
    fun x l => far_le hT₁ hT₂ hr1 hκ x l⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
