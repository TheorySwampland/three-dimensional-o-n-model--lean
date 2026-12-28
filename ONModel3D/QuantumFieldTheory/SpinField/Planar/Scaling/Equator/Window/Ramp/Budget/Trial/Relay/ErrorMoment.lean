module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Balance

/-! The even-template estimate and the even prediction of a wired
window suffice for every even moment of the full square-root loss.
The actual exterior measure need not equal the reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {T J : Finset Site} {α C K N h x b : ℝ} {r l d s p : ℕ}
open NonGaussian.Qualification (amplitude amplitude_pos)
open Angle (evenLoss continuous_evenLoss harmonic_nonneg)

variable {A B : ℝ}

/-- The two even quantities used in the angular comparison. -/
structure EvenBounds (ν μ η : State) (o : Site) (l d p : ℕ) (A B : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ B
  loss : (∫ σ, evenLoss betaChi μ (move o (box d)) (move o (box l)) σ ^ p ∂η.toMeasure) ≤
    (A * cost ν l d) ^ p
  deficit : (∫ σ, (1 - fraction betaChi μ (move o (box d)) (move o (box l)) σ) ^ p
    ∂η.toMeasure) ≤ (B * (amplitude ν d / amplitude ν l)) ^ p

theorem first_pos (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (move o (box d))) :
    0 < harmonic betaChi μ (move o (box d)) (move o (box l)) 1 := by
  rcases le_or_gt (harmonic betaChi μ (move o (box d)) (move o (box l)) 1) (1 / 8) with h | h
  · have hp := div_pos (leg_pos a.free d) (leg_pos a.free l)
    exact pos_of_mul_pos_right (hp.trans_le (first_lower a hl hd hμ h)) (by positivity)
  exact lt_trans (by norm_num) h

theorem full_moment (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (move o (box d))) (hp : Even p) (hp' : p ≠ 0)
    (hs : harmonic betaChi μ (move o (box d)) (move o (box l)) 1 ≤ 1 / 16)
    (hk : 0 ≤ K)
    (hw : harmonic betaChi μ (move o (box d)) (move o (box l)) 2 ≤
      K * (amplitude ν d / amplitude ν l))
    (he : EvenBounds ν μ η o l d p A B) :
    (∫ σ, error betaChi μ (move o (box d)) (move o (box l))
      (signal betaChi μ (move o (box d)) (move o (box l))) σ ^ p ∂η.toMeasure) ≤
      (factor A B (16384 * C ^ 2) K * cost ν l d) ^ p := by
  let t := harmonic betaChi μ (move o (box d)) (move o (box l)) 1
  let w := harmonic betaChi μ (move o (box d)) (move o (box l)) 2
  have hc := cube_inside o hd
  have ht : 0 < t := first_pos a hl hd hμ
  have hz : 0 ≤ w := harmonic_nonneg betaChi_pos.le μ hc 2
  have hu := first_lower a hl hd hμ (hs.trans (by norm_num))
  have h₁ := mul_nonneg he.nonneg.1 (cost_nonneg a.free l d)
  have h₂ := mul_nonneg he.nonneg.2 (div_pos (amplitude_pos a.free d) (amplitude_pos a.free l)).le
  have hg : Continuous fun σ => 1 - fraction betaChi μ (move o (box d)) (move o (box l)) σ :=
    continuous_const.sub (continuous_fraction _ _ _ _)
  refine (integral_three_power η.toMeasure (a := 24) (b := 48 * (w / t ^ 2))
    (c := 480 * w ^ 2) hp hp' (continuous_evenLoss _ _ _ _) hg (by norm_num) (by positivity)
    (by positivity) h₁ h₂ (fun _ => loss_nonneg _ _ _) (hμ.per_exterior hc ht hs)
    he.loss he.deficit).trans ?_
  exact pow_le_pow_left₀ (by positivity) (total_cost a.free hd ht hz hk he.nonneg.2 hu hw A) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
