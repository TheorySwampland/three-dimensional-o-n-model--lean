module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The two gains on an actual XY free wall control the two
Taylor corrections uniformly in a moving potential. Only its
third and fourth spatial derivatives enter the estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter
open Mesh Response
open Equator.Peak.Wall (terminal)
open Speed (error)

variable {ν : Grid.Law} {α κ ξ σ A C : ℝ} {k : ℕ}

private theorem free_gains (hν : IsFreeBoundaryState betaChi ν) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Local.WallGain ν (2+a) Local.Odd ∧ Local.WallGain ν (1+b) (Local.Centered ν) := by
  have ht := Current.bounded_twist
  have hs := Stress.Fixed.Shell.detects hν ht
  obtain ⟨a,F,ha,_,hF,ho⟩ := Displacement.oddGain_of_singleBox hν ht
    (Equator.Window.Ramp.Shell.single_free hν)
  obtain ⟨b,G,hb,hG,he⟩ := Displacement.evenGain hν ht
  exact ⟨a,b,ha,hb,Local.odd_wall_gain hν ht hs ho ha hF,Local.even_wall_gain hν ht hs he hb hG⟩

private theorem price_scale (W : Grid.Window) (k j : ℕ) (C z : ℝ) :
    Response.Root.price W k j (24*(6*C)) * z =
      Response.Root.price W k j (24*(6*(C*z))) := by
  unfold Response.Root.price
  dsimp only
  ring

theorem pointwise (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hC : 0 < C)
    (N : ℕ) (P p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let L := predictionRadius ξ σ t
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin N → Site} {a : Site},
        (∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i - x j‖) →
        (∀ i, 24*(L:ℝ) ≤ ‖a - x i‖) →
        ∀ B : Potential,
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ C*(error ξ t^σ)^(-P)) →
        ∀ l : Fin N → Fin 2,
        |pairing ν (full ν W H k n h (depth A h) B a) a (probe z n h l x) -
         pairing ν (linearArray ν W H k A B h n a) a (probe z n h l x)| ≤
          2 * error ξ t ^ p := by
  obtain ⟨a,b,ha,hb,ho,he⟩ := free_gains hν
  have hc (j : ℕ) := Response.Root.price_pos W hk j
    (show 0 < 24*(6*C) by positivity)
  have h₁ := external_gain hν ho (by positivity) ha (j := 1) (by push_cast; ring)
    hp hA hξ hξ₁ hσ hδ (hc 1) N P p
  have h₂ := external_gain hν he (by positivity) hb (j := 2) (by push_cast; ring)
    hp hA hξ hξ₁ hσ hδ (hc 2) N P p
  filter_upwards [h₁,h₂,scale hp hA] with t h₁ h₂ s
  intro n h L z x y hx hy B hB l
  have hu := Speed.error_pos ξ t
  have hv := regular B (show 0 < C*(error ξ t^σ)^(-P) by positivity)
    (fun i j => hB i j 3 (by decide)) (fun i j => hB i j 4 le_rfl)
  have hq := quadratic s hν W H hk hv y
  have hr := remainder s hν W H hk hv y
  rw [full_pairing s hν W H hk hv y (continuous_probe z n h l x),two_mul]
  apply (abs_add_le ..).trans
  simp only [price_scale] at h₁ h₂
  exact add_le_add (h₁ hx hy hq.1 hq.2 l) (h₂ hx hy hr.1 hr.2 l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
