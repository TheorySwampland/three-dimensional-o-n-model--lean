module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Leg
import Mathlib.Tactic.Positivity

/-! Compare a genuine marker with the spin at the center of its own
cell. Both copies in the calibration pair have zero rounding error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Filter NonGaussian Real
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Equator.Rigid (axialUnit)
open Selection.Observation.Estimate
open Recovery.Letter
open Magnetic.Word.Cube (Good)
open scoped Classical

variable {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ}

set_option maxHeartbeats 1100000 in
theorem sensor_lower (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (h : Correct ν ψ e ξ τ) (K : ℝ) (hK : 0 < K) :
    ∃ α > (0:ℝ), ∃ d ≥ 1, ∃ M > (0:ℝ), ∃ H ≥ (0:ℝ),
      ∀ {A : Type} [Fintype A] {l : ℕ} (P : Sensor (A × Tag.Bits) 0 l),
      d ≤ l → Chain.Admissible ν ψ e ξ τ P →
      ∀ {N D : ℕ} {η : ℝ}, d*l ≤ N → 16*N ≤ D → (D:ℝ) ≤ K*N →
        Single.gain α l N ≤ η → η ≤ 1 → H*η ≤ 1/2 →
        leg ν D ≤ M * √(pair ν (Tag.average P 0) (Tag.average P 0) D) * leg ν l := by
  obtain ⟨α,C,U,a,g,hu,ha,hprice⟩ := h
  obtain ⟨D₀,hD,J,hJ,hs⟩ := strong (k := 1) le_rfl (by decide)
  obtain ⟨H,hH,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin ht
  obtain ⟨M,hM,hc⟩ := Single.center_upper g hH hp
  obtain ⟨C₀,h₀,hcost⟩ := Cube.cost hν ht
  let d := max 2 D₀
  let W := 2*(C*K)
  let P₀ := J * (C * (1+M*U+U))
  let B := max 1 (max (M*(C*3)*W) (W*P₀/a))
  have hB : 1 ≤ B := le_max_left ..
  have h₂ : M*(C*3)*W ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₃ : W*P₀/a ≤ B := (le_max_right ..).trans (le_max_right ..)
  have h₄ : 2 ≤ d := le_max_left ..
  have h₅ : D₀ ≤ d := le_max_right ..
  have hC := g.constant_pos
  have hw : 0 < W := by unfold W; positivity
  have hP : 0 ≤ P₀ := by unfold P₀; positivity
  refine ⟨α,g.pos,d,by omega,4/a,by positivity,loss C₀ B,by unfold loss; positivity,?_⟩
  intro A _ l P hl hx N D η hn hd hq he he' hr
  have hl' : 1 ≤ l := by omega
  have hlN : l ≤ N := (Nat.le_mul_of_pos_left _ (by omega : 0 < d)).trans hn
  have hn' : 2 ≤ N := by omega
  have hD' : 0 < D := by omega
  let q : Spacing := ⟨(D:ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr hD')⟩
  let Z := (axialUnit hν q).val
  have hz : 0 < Z := (axialUnit hν q).property
  have hmesh : meshRadius q = D := meshRadius_reciprocal D hD'
  have hW : Z * leg ν N ≤ W := unit_bound hν q g (by omega) (by omega) (by rwa [hmesh])
  have hη := (Single.gain_pos α hl' (by omega : 1 ≤ N)).le.trans he
  obtain ⟨b,hb,hfit⟩ := hprice P hl' hx
  have hb' := pos_of_mul_pos_left (ha.trans_le hb) (leg_pos hν l).le
  refine reference_lower hν hcost h₀ hB (by omega : 1 ≤ N) hd hmesh ha hb
    (hx.1.vector.continuous 0)
    ((hx.1.vector.support 0).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hlN)))
    rfl hη he' hr ?_ ?_
  · exact (direct_point g hc hM hn' (r := 0) (by omega)
      (WallGate.origin_mem 0) hz hW 0).enlarge (by positivity) h₂
  have hf := residual hs hD g hc hM (h₅.trans hl)
    ((Nat.mul_le_mul_right l h₅).trans hn) (hx.1.vector.continuous 0)
    (hx.1.vector.support 0) (hx.1.marker.bound 0) (hfit l le_rfl).1 hu 0
    (fun n h => (hfit n h).2 0)
  rw [← mul_assoc J] at hf
  have hh := scale hf (b/Z)⁻¹
  rw [smul_sub,smul_smul,show (b/Z)⁻¹*b = Z by rw [inv_div,div_mul_cancel₀ _ hb'.ne']] at hh
  rw [scaled]
  exact hh.enlarge (mul_nonneg (abs_nonneg _)
    (mul_nonneg hP (Single.price_pos hν α hl' (by omega : 1 ≤ N)).le))
    ((charge_cost hν hl' (by omega : 1 ≤ N) ha hb' hz hb hW hP).trans
      (mul_le_mul h₃ he (Single.gain_pos α hl' (by omega : 1 ≤ N)).le (zero_le_one.trans hB)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
