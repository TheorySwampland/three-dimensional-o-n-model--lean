module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic

/-! Edge expansion and polarization of the two angle costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open LeeYang
open LayerBridge.Capacity (mean_sub)
open ExternalField.Decay (continuous_coord mean_combine)
open Probe (continuous_action)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ) (p q : Fin N)

omit [Fintype V] in
theorem continuous_current (e : E) : Continuous (current A p q e) :=
  continuous_const.mul (((continuous_coord (A.u e) p).mul (continuous_coord (A.v e) q)).sub
    ((continuous_coord (A.u e) q).mul (continuous_coord (A.v e) p)))

omit [Fintype V] in
theorem continuous_contact (e : E) : Continuous (contact A p q e) :=
  continuous_const.mul (((continuous_coord (A.u e) p).mul (continuous_coord (A.v e) p)).add
    ((continuous_coord (A.u e) q).mul (continuous_coord (A.v e) q)))

omit [Fintype V] in
theorem continuous_flow (b : E → ℝ) : Continuous (flow A p q b) :=
  continuous_finsetSum _ fun e _ => (continuous_current A p q e).const_mul _

theorem mean_flow_mul (b c : E → ℝ) :
    mean (A.action f) (fun σ => flow A p q b σ * flow A p q c σ) =
      ∑ e, ∑ d, b e * c d *
        mean (A.action f) (fun σ => current A p q e σ * current A p q d σ) := by
  refine Eq.trans (congrArg _ (funext fun σ => ?_)) (Stiffness.Slab.mean_double
    (continuous_action A f) (F := fun e d σ => current A p q e σ * current A p q d σ)
    (fun e d => (continuous_current A p q e).mul (continuous_current A p q d))
    fun e d => b e * c d)
  rw [flow, flow, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring

theorem P_eq (b : E → ℝ) : P A f p q b =
    (∑ e, b e ^ 2 * mean (A.action f) (contact A p q e)) -
      ∑ e, ∑ d, b e * b d *
        mean (A.action f) (fun σ => current A p q e σ * current A p q d σ) := by
  have hH := continuous_action A f
  have hc := continuous_contact A p q
  have hs : Continuous (fun σ => ∑ e, b e ^ 2 * contact A p q e σ) :=
    continuous_finsetSum _ fun e _ => (hc e).const_mul _
  have hm := mean_combine hH (fun e => b e ^ 2) (fun _ => 0) _ _ hc hc
  simp only [zero_mul, add_zero] at hm
  rw [P, mean_sub _ (G := fun σ => flow A p q b σ ^ 2) hs ((continuous_flow A p q b).pow 2) hH,
    hm, ← mean_flow_mul]
  simp only [sq]

def mixed (b c : E → ℝ) : ℝ :=
  (∑ e, b e * c e * mean (A.action f) (contact A p q e)) -
    ∑ e, ∑ d, b e * c d *
      mean (A.action f) (fun σ => current A p q e σ * current A p q d σ)

theorem mixed_eq (b c : E → ℝ) :
    mixed A f p q b c = (P A f p q (b+c) - P A f p q (b-c)) / 4 := by
  have h (b : E → ℝ) : P A f p q b =
      (∑ e, b e ^ 2 * mean (A.action f) (contact A p q e)) -
        mean (A.action f) (fun σ => flow A p q b σ * flow A p q b σ) := by
    rw [P_eq, mean_flow_mul]
  rw [mixed, ← mean_flow_mul, h, h]
  have hs : (∑ e, (b+c) e ^ 2 * mean (A.action f) (contact A p q e)) -
      (∑ e, (b-c) e ^ 2 * mean (A.action f) (contact A p q e)) =
        4 * ∑ e, b e * c e * mean (A.action f) (contact A p q e) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hf := continuous_flow A p q
  have ht : mean (A.action f) (fun σ => flow A p q (b+c) σ * flow A p q (b+c) σ) -
      mean (A.action f) (fun σ => flow A p q (b-c) σ * flow A p q (b-c) σ) =
        4 * mean (A.action f) (fun σ => flow A p q b σ * flow A p q c σ) := by
    rw [← mean_sub _ (F := fun σ => flow A p q (b+c) σ * flow A p q (b+c) σ)
      (G := fun σ => flow A p q (b-c) σ * flow A p q (b-c) σ) ((hf (b+c)).mul (hf (b+c)))
      ((hf (b-c)).mul (hf (b-c)))
      (continuous_action A f), ← LayerBridge.Capacity.mean_const_mul]
    refine congrArg _ (funext fun σ => ?_)
    simp only [flow, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  linarith only [hs, ht]

theorem polar_eq (b c : E → ℝ) :
    polar A f b c = mixed A f A.i A.j b c - mixed A f A.k A.j b c := by
  rw [polar, gap, gap, mixed_eq, mixed_eq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
