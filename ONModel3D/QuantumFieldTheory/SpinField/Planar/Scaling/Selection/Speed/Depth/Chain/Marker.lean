module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Calibrate the true exterior coefficient of every permitted marker.
The positive interval is chosen before the auxiliary normalization
windows and before the block size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open Thermal.Exclusion.Wall.Prediction (pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open Selection.Observation.Estimate

variable {ν : State} {α C K U A B ε : ℝ} {ψ : RealTest} {l R : ℕ}

private theorem change_radius (g : Growth ν α C) (hl : 1 ≤ l) (hr : l ≤ R)
    (hr' : R ≤ 15*l) (d : ℕ) :
    (leg ν d / leg ν R) / (15*C) ≤ leg ν d / leg ν l := by
  have hc := g.constant_pos
  have hle : leg ν l ≤ 15*C * leg ν R := by
    have ht : (R:ℝ) / l ≤ 15 :=
      (div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr (by exact_mod_cast hr')
    have ha := Single.leg_le g hl hr
    rw [mul_comm C] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht hc.le) (leg_pos g.free _).le)
  rw [show leg ν d / leg ν R / (15*C) = leg ν d / (leg ν R * (15*C)) by ring]
  exact div_le_div_of_nonneg_left (leg_pos g.free d).le (leg_pos g.free l)
    (hle.trans_eq (mul_comm ..))

theorem marker_charge (r : Rates ν K A B) (g : Growth ν α C)
    (hu : Single.Uniform ν α U) (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (he : 0 < ε) :
    ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀, ∃ δ a₀ : ℝ, 0 < δ ∧ 0 < a₀ ∧
      ∀ l R : ℕ, 1 ≤ l → l ≤ R → R ≤ 15*l →
      ∀ X : Fin 2 → Observable, VectorTest (box l) X → (∀ j σ, |X j σ| ≤ 1) →
        (∫ σ, |X 0 σ - ε * Real.sin (t * Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)|
          ∂ν.toMeasure) ≤ δ →
        ∃ b, a₀ ≤ b * leg ν R ∧ ∀ s, R ≤ s → Single.Fit ν α X R s b U := by
  obtain ⟨a,V,ha,hprof⟩ := Stair.profiles g h₀ hn
  have hk := zero_lt_one.trans_le r.constant
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨t₀,ht₀,hcal⟩ := calibrated g hk ha V he
  refine ⟨t₀,ht₀,fun t ht => ?_⟩
  obtain ⟨δ,u,v,hδ,hp',_,hc⟩ := hcal t ht.1 ht.2
  let M := u * (a/(64*C)) / (15*C)
  have hC := g.constant_pos
  have hM : 0 < M := by unfold M; positivity
  refine ⟨δ,M * leg ν 1 / K,hδ,div_pos (mul_pos hM (leg_pos g.free _)) hk,?_⟩
  intro l R hl hr hr' X hx hb hnear
  have hx' : VectorTest (box R) X := ⟨hx.toColors,hx.continuous,fun j =>
    (hx.support j).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hr))⟩
  have hf (j) := IsBoundedObservable.of_continuous (hx.continuous j)
  obtain ⟨b,hb'⟩ := hu R (hl.trans hr) 1 zero_le_one X hx.toColors hf hx'.support
    (fun j => Single.prediction_bounded (hl.trans hr) (hf j) (hb j))
  rw [mul_one] at hb'
  refine ⟨b,charge_floor g hk hH hp (r.magnetic 0) (hl.trans hr) hx' hM ?_ hb',hb'⟩
  intro d hd hsep
  have hld := hr.trans hd
  have hs := hsep.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hr))
  obtain ⟨hf',hv⟩ := hprof l hl
  obtain ⟨hu',hratio⟩ := hc hl hld hs (r.magnetic 0 l d hl hld) hf' hv hx (hb 0) hnear
  have hh := (le_div_iff₀ hu').mp hratio.1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hf'.lower g hl hld) hp'.le).trans hh)
  rw [← mul_assoc]
  refine (le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (change_radius g hl hr hr' d)
      (by positivity : 0 ≤ u * (a/(64*C))))
  unfold M
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
