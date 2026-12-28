module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Fit

/-! The exact ratio of the two aligned responses cancels both colours.
The scalar is paid for in units of the inner magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open NonGaussian (betaChi)
open Recovery.Layer.Match (VectorTest response ratio wall residual)

variable {μ ν : State} {α C K B L : ℝ} {l d R : ℕ} {X : Fin 2 → Observable}

def multiple (C K : ℝ) := 64 * C * K

theorem coefficient (a : Growth ν α C) (hK : 0 ≤ K) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (box d)) (hs : harmonic betaChi μ (box d) (box l) 1 ≤ 1/8)
    (hu : 4 * harmonic betaChi μ (box d) (box l) 1 ≤ K * leg ν d / leg ν l)
    (hx : VectorTest (box l) X) (hL : 0 ≤ L) (hb : ∀ σ, |X 0 σ| ≤ L) :
    |ratio betaChi (box d) X (center l)| * leg ν l ≤ multiple C K * L := by
  have hc := a.constant_pos
  have hp := leg_pos a.free d
  have hq := leg_pos a.free l
  have hr := center_lower a hl hd
  have hz := (div_pos hp (by positivity : 0 < 64*C)).trans_le hr
  have hn := numerator hμ hd hs hu hx hL hb
  rw [ratio, abs_div, abs_of_pos hz, div_mul_eq_mul_div, div_le_iff₀ hz]
  have hm : 0 ≤ multiple C K * L := by unfold multiple; positivity
  refine (mul_le_mul_of_nonneg_right hn hq.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr hm)
  unfold multiple
  field_simp

theorem cancellation (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (box d)) (hx : VectorTest (box l) X) :
    response betaChi (box d)
      (residual X (center l) (ratio betaChi (box d) X (center l))) = 0 := by
  have hc := a.constant_pos
  have hp := leg_pos a.free d
  have hz := (div_pos hp (by positivity : 0 < 64*C)).trans_le (center_lower a hl hd)
  have ha := Critical.Cut.box_subset hd
  rw [hx.response_sub (center_local hl) (hμ.inside _ ha).window ha, ratio,
    div_mul_cancel₀ _ hz.ne', sub_self]

theorem residual_bound {b : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i σ, |center l i σ| ≤ B * leg ν l)
    (hb : |b| * leg ν l ≤ K * L) (hx : ∀ i σ, |X i σ| ≤ L) (i : Fin 2)
    (σ : SpinConfiguration 2) :
    |residual X (center l) b i σ| ≤ (1 + B * K) * L := by
  change |X i σ - b * center l i σ| ≤ _
  refine (abs_sub _ _).trans <| le_trans (b := L + B * (K * L)) (add_le_add (hx i σ) ?_) ?_
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hc i σ) (abs_nonneg _)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hb hB))
  · exact le_of_eq (by ring)

private theorem wall_sub (X Y : Observable) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) (D : Finset Site) (b : ℝ) (σ : SpinConfiguration 2) :
    wall betaChi D (X - b • Y) σ =
      wall betaChi D X σ - b * wall betaChi D Y σ := by
  simp only [wall, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_sub (hx.integrable _) ((hy.integrable _).const_mul _), integral_const_mul]

theorem predict_residual (hl : 1 ≤ l) (hR : l ≤ R)
    (hx : VectorTest (box l) X) (b : ℝ) (i : Fin 2) :
    prediction (X i - b • spin i) R =
      ∫ σ, |wall betaChi (box (R-1)) (residual X (center l) b i) σ| ∂(freeCube R).toMeasure := by
  have hi := IsBoundedObservable.of_continuous (hx.continuous i)
  have hs : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have hc := IsBoundedObservable.of_continuous ((center_local hl).continuous i)
  rw [prediction_wall (hi.sub (hs.smul b)).1]
  refine integral_congr_ae (.of_forall fun σ => congrArg abs ?_)
  change wall betaChi _ (X i - b • spin i) σ = wall betaChi _ (X i - b • center l i) σ
  rw [wall_sub _ _ hi hs,wall_sub _ _ hi hc,center_tower (Nat.sub_le_sub_right hR 1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
