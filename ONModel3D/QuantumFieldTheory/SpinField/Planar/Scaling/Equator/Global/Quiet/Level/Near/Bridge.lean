module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split a cap reading into the difference on the two sides of
an axisymmetric bridge and the reading of a source changed only
near the separating circle. Both comparisons are uniform in the
angle of the original cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Filter MeasureTheory Metric Real Set
open Planar.Recovery.Plane (space)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open UniqueCFT.Modular.Inclusion (Ground)
open Condition.Close (Uniform)
open scoped Topology

variable {Q : FieldLaw 2} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Ground H} {J : space Q →ₗᵢ[ℂ] H}
    {Δ v κ l τ : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ}

def skew (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) (U : ℝ) (p : ℝ → ℝ) :=
  cost hu G J (radial (3-Δ) U p) - cost hu G J (radial (3-Δ) U (reverse p))

theorem bridge_error (hr : FirstZero.RegularLaw (Q.map fun w => v • w)) (hd : Δ ∈ Ioo (0:ℝ) 1)
    (hm : Approximable (planeNet G.net (ball 0 2))) (hΩ : ‖G.vacuum‖ = 1)
    (hp : Priced hu G J) (hh : Uniform hu G J)
    (hl : 0 < l) (hk : κ < 1) (hτ : τ < 1) :
    ∀ᶠ T : ℝ in atTop,
      let d := 3-Δ
      let M := T^(1/d)
      ∀ s : ℝ, M^(-τ) ≤ s → s ≤ 1 →
      ∀ c U : ℝ, |c| ≤ κ → l*T ≤ U → U ≤ T →
      |cost hu G J (radial d U (cap d c)) - skew hu G J U (bridge d c s) -
        cost hu G J (source d U (rim d c s))| ≤ 2*price Δ ((1-κ)^(-d))/T := by
  let d := 3-Δ
  have hδ : 0 < d := by unfold d; linarith only [hd.2]
  have hC := rpow_pos_of_pos (sub_pos.mpr hk) (-d)
  have ht := tendsto_rpow_atTop (one_div_pos.mpr hδ)
  have hh' := compare hr hd hm hΩ hp hh hC (floor_pos d hl)
    (show (1+τ)/2 < 1 by linarith only [hτ])
  have hg := Condition.Mesh.shrink hτ (show (1:ℝ) ≤ 16 by norm_num) 0
  filter_upwards [hh',ht.eventually hg,eventually_gt_atTop 0] with T hc' hM hT
  intro d' M s hs hs' c U hc hu' hU
  obtain ⟨_,h₀,h₁,_⟩ := hM s hs
  have h₂ : s/16 ≤ 1 := by linarith only [hs']
  have h₃ := (mul_pos hl hT).le.trans hu'
  have ha := hc' (s/16) h₁ h₂ ((cap_bound hδ.le hk hc).upper h₃ hU hk)
    ((bridge_bound hδ.le hk hc s).upper h₃ hU hk)
    (cap_along hd hk hc h₀ hs' hT.le hl hu')
  have hb := hc' (s/16) h₁ h₂ ((reverse_bound hδ.le hk hc s).upper h₃ hU hk)
    ((rim_bound hδ.le hk hc s).upper h₃ hU hk)
    (rim_along hd hk hc h₀ hs' hT.le hl hu')
  rw [skew,show ∀ a b c e : ℝ, a - (b-c) - e = (a-b)+(c-e) by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by rw [← two_mul,mul_div_assoc]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
