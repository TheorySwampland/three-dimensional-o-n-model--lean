module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Vacuum.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The node hypotheses used by the physical primary estimate.
The thick end uses the unit preparation. The thin end uses a
repeated sweep with separately restored circular shoulders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum

open Real Set
open scoped ENNReal

variable {u d t y w C B ε η : ℝ}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Twist.Fan (Strip Step Panel radius point angle)
open Read.Dyadic (Detects)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {k n N j : ℕ} {p q c R : ℝ}

local notation "M" => planeNet G.net

omit [TopologicalSpace.SeparableSpace H] in
theorem thick_bound (hΩ : ‖G.vacuum‖ = 1) (hC : 0 ≤ C) (hη : 0 < η)
    (ht : t ∈ Ioc (0:ℝ) 1) (hy : η ≤ root t)
    (h : Circle.prepared M G.vacuum p q u R k n j (C*Log.loss u 30*t^(-(2:ℝ)))) :
    Circle.vacuum M G.vacuum p q R k n j ((C/η^17)*Log.loss u 30*root t) := by
  let : Nontrivial H := ⟨G.vacuum,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hn : ‖(1 : H →L[ℂ] H)‖ ≤ Real.exp 1 := by
    rw [CStarRing.norm_one]
    exact Real.one_le_exp zero_le_one
  have he := h 1 le_rfl 1 (one_mem _) hn (by simpa using hΩ)
  rw [one_apply_eq_self,one_pow,mul_one] at he
  have hk := thick (root_mem ht).1 hη hy hC u
  rw [power ht.1] at hk
  exact he.trans (ENNReal.ofReal_le_ofReal hk)

omit [TopologicalSpace.SeparableSpace H] in
theorem increase {D : ℝ} (h : Circle.vacuum M G.vacuum p q R k n j (C*Log.loss u 30*t))
    (hl : C ≤ D) (ht : 0 ≤ t) :
    Circle.vacuum M G.vacuum p q R k n j (D*Log.loss u 30*t) :=
  LE.le.trans h (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by unfold Log.loss; positivity)) ht))

theorem costs (hm : Seamless M) (hΩ : ‖G.vacuum‖ = 1) (hd : Cell.Dilates G)
    (hv : Detects M G.vacuum) (hr : Rim.Small G) (hc : c ∈ Ioc (0:ℝ) (1/16)) :
    ∃ ε A B : ℝ, 0 < ε ∧ 0 < A ∧ 0 < B ∧
      ∀ {k N n j : ℕ} {u t : ℝ}, Fan.width k 0 ≤ ε →
      Mesh.Setting M k N (radius u 1) (radius u 2) u t c →
      n ≤ N → j < count k n → Mesh.Costs M G.vacuum k N n j u t A B 2 (1/32) 30 := by
  obtain ⟨δ,η,B,hδ,hη,hB,hp⟩ := thin hm hΩ hd hv hr
  obtain ⟨ε,A,hε,hA,hg⟩ := Circle.growth hm hv hc
  refine ⟨min δ ε,A,max B (A/η^17),by positivity,hA,hB.trans_le (le_max_left ..),?_⟩
  intro k N n j u t hw h hn hj
  have ht := Fan.relative_mem N n
  have hy := root_mem ht
  have hz := Exact.multiplier_range h.choice.index
  have hb := hg h.positive (le_min_iff.mp hw).2 h.strip.positive h.strip.narrow h.height hn hj hz
  refine Circle.costs hb ?_
  rw [show (4:ℝ)*(1/32) = 1/8 by norm_num]
  by_cases hl : root (Fan.relative N n) < η
  · have hd' := Fan.panel h.strip h.positive hc.2 h.height hn hj hz.1
    exact increase (hp hd' ((Fan.narrower h.positive n).trans (le_min_iff.mp hw).1)
      hy hl (bound h.positive hc.2 h.height hn)) (le_max_left _ _) hy.1.le
  exact increase (thick_bound hΩ hA.le hη ht (le_of_not_gt hl) hb) (le_max_right _ _) hy.1.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Vacuum
end
