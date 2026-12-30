module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison on the enlarged current wall, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Relay

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory StatisticalMechanics

open NonGaussian.Threshold (axial boxSum_mono)
open Plan.Scale
open Substitute (Prior divergence bitCost)

variable {ν μ : State} {o : Site} {α C K N h x : ℝ} {r s l d : ℕ}

theorem twice_leg (a : Plan.Scale.Growth β ν α C T) (hs : 1 ≤ s) (hT : 2 * s ≤ T) :
    leg ν s ≤ 4 * C * leg ν (2 * s) := by
  have hC := a.constant_pos
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have h := (a.volume hs (by omega)).1.trans (mul_le_mul_of_nonneg_left
    ((Row.boxSum_mono a.free (show s ≤ 2 * s by omega)).trans (a.volume (by omega) hT).2) hC.le)
  have he := Plan.Scale.leg_pos a.free (2 * s)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Plan.Scale.leg_sq a.free, mul_pow, Plan.Scale.leg_sq a.free]
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity)
  push_cast
  have ha := Row.axial_nonneg a.free (2 * s)
  nlinarith only [show 0 ≤ C ^ 2 * (s : ℝ) ^ 3 * NonGaussian.Threshold.axial ν (2 * s) by positivity]

theorem room_twice (t : Plan.Scale.Level β ν α C N h r x) :
    2 * Plan.Scale.radius r N x ≤ trialRadius r N α h x := by
  apply Nat.le_floor
  rw [Real.rpow_add t.pos, ← mul_assoc, Nat.cast_mul, Nat.cast_two, mul_comm (2 : ℝ)]
  exact mul_le_mul (radius_bound t.inner t.large.le t.start).2 t.two (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _))

theorem Wired.widen (w : Wired β ν μ o l d K) (a : Plan.Scale.Growth β ν α C T) (hk : 1 ≤ K) :
    Wired β ν μ o l d (4 * C * K) := by
  have hK : K ≤ 4 * C * K := by
    exact le_mul_of_one_le_left (zero_le_one.trans hk) (by linarith only [a.constant])
  exact fun y i => (w y i).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Plan.Scale.leg_pos a.free d).le) (Plan.Scale.leg_pos a.free l).le)

theorem Wired.double_bound (w : Wired β ν μ o (2 * s) d K) (a : Plan.Scale.Growth β ν α C T)
    (hs : 1 ≤ s) (hT : 2 * s ≤ T) (hk : 1 ≤ K) :
    ∀ y i, |wire β μ (move o (box d)) (move o (box (2 * s))) y i| ≤
      4 * C * K * leg ν d / leg ν s := by
  intro y i
  refine (w y i).trans ?_
  rw [div_le_div_iff₀ (Plan.Scale.leg_pos a.free _) (Plan.Scale.leg_pos a.free _)]
  refine (mul_le_mul_of_nonneg_left (twice_leg a hs hT)
    (mul_nonneg (zero_le_one.trans hk) (Plan.Scale.leg_pos a.free d).le)).trans_eq ?_
  ring

theorem wide_variation (t : Plan.Scale.Level β ν α C N h r x) (hh : h ≤ margin α / 16384) :
    N ^ (-(margin α / 4096)) ≤ limit ν α N h r x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (t.profile.keep_bound t.large.le t.start t.finish).1 (Real.rpow_nonneg t.pos.le _))
  rw [← Real.rpow_add t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  have hn := t.narrow
  rw [sigma_eq] at hn
  linarith only [hh, hn, t.width]

theorem TrialThreshold.restore_of_le (u : TrialThreshold α C K N h)
    (t : Plan.Scale.Level β ν α C N h r x) {B c V : ℝ}
    (h₀ : 0 ≤ V) (hv : V ≤ limit ν α N h r x)
    (hb : (B / c) ^ 2 ≤ (K / (128 * C)⁻¹) ^ 2 * N ^ (-sigma α h / 4)) :
    let E := limit ν α N h r x
    128 * (B / c) ^ 2 ≤ 1 - Plan.Scale.keep α h (Q ν r N) (D ν r N) N x ∧
    100 * (2 * (V + E)) + 128 * (B / c) ^ 2 * (Real.sqrt (2 * (V + E))) ^ 2 ≤
      Plan.Scale.keep α h (Q ν r N) (D ν r N) N x := by
  intro E
  have he : 2 * (V + E) ≤ 4 * Plan.Scale.keep α h (Q ν r N) (D ν r N) N x * N ^ (-(epsilon α * h) / 4) := by
    rw [mul_assoc]
    change _ ≤ 4 * E
    change V ≤ E at hv
    linarith only [hv]
  exact t.promote u hb he (by
    rw [Real.sq_sqrt (by linarith only [hv, h₀])]
    exact he)

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
  {A T : Finset Site} {g : SpinConfiguration 2 → Fin 2 → ℝ}
  {σ : Z → SpinConfiguration 2} {m : Z → Fin 2 → ℝ} {k : Z → Pattern 2 A → ℝ}

/-- The same retention probability works on the enlarged current wall.
The reference is used only inside the auxiliary wall. Old observations enter
through the variation and trial-mean perturbations on good inputs. -/
theorem compare_wide (t : Plan.Scale.Level β ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (hμ : Reference β ν μ (move o (box (wallRadius r N α h x))))
    (hA : A ⊆ move o (box (2 * Plan.Scale.radius r N x))) (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hw : Wired β ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : Wired β ν μ o (2 * Plan.Scale.radius r N x) (wallRadius r N α h x) K)
    (hg : ∀ i, Continuous fun τ => g τ i) (hg' : ∀ τ i, |g τ i| ≤ 1)
    (hσ : Continuous σ) (hcont : Continuous k.uncurry) (hk' : ∀ z y, 0 < k z y)
    (hm : ∀ i, Continuous fun z => m z i) (hm' : ∀ z i, |m z i| ≤ 1 / 4)
    (he : ∀ᵐ z ∂ρ, budget β μ T (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) g (σ z) ≤ limit ν α N h r x)
    (hv : ∀ᵐ z ∂ρ, (∫ y, |k z y - channel β μ T A (σ z) y| ∂base μ A) ≤
      N ^ (-(margin α / 4096)))
    (ht : ∀ᵐ z ∂ρ, ∀ i, (m z i - bare β T (offset o (trialRadius r N α h x))
      (trialWeight ν r N α h x) (σ z) i) ^ 2 ≤ N ^ (-(margin α / 4096))) (P Q' : Substitute.Prior ρ) :
    let p := Plan.Scale.keep α h (Q ν r N) (D ν r N) N x
    Substitute.divergence (base μ A) (P.out k) (Q'.out k) ≤
      (1 - p) * Substitute.bitCost (P.mean m) (Q'.mean m) + p * Substitute.divergence ρ P.d Q'.d := by
  have hl := room_twice t
  have hd : trialRadius r N α h x ≤ wallRadius r N α h x := t.radii.2.1.le
  have hF := offset_subset o (trialRadius r N α h x)
  have hk'₁ : 1 ≤ 4 * C * K :=
    one_le_mul_of_one_le_of_one_le (by linarith only [t.growth.constant]) hk
  have hw' := hw.widen t.growth hk
  obtain ⟨hc,hb⟩ := Wired.ratio t u hk'₁ hμ hw'
  obtain ⟨h₁,h₂⟩ := (TrialThreshold.restore_of_le u) t (Real.rpow_nonneg t.pos.le _) (wide_variation t hh) hb
  have hs' := hs.double_bound t.growth (radius_pos t.inner t.large.le t.start)
    (hl.trans (hd.trans t.wall)) hk
  exact compare_priors hμ.inside (hA.trans (cube_inside o hl)) (cube_inside o hd) hT hF
    (hμ.centered _ (hF.trans (cube_inside o hd)) _) hg hg'
    (fun y i => (hw' y i).trans ((TrialThreshold.bound u) t hk'₁))
    (wire_bound hμ.inside hA (cube_inside o (hl.trans hd)) hs')
    hc hσ hcont hk' hm hm' he hv ht h₁ h₂ P Q'

end

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory StatisticalMechanics LayerBridge.Surface


open Plan.Scale

variable {ν μ η : State} {o : Site} {T J : Finset Site} {α C K N h x b : ℝ} {r l d s p : ℕ}

variable (β) in
def predictor (μ : State) (o : Site) (r : ℕ) (N α h x : ℝ) :=
  signal β μ (move o (box (wallRadius r N α h x)))
    (move o (box (trialRadius r N α h x)))

variable (β) in
def rejected (ν μ : State) (o : Site) (T : Finset Site) (r : ℕ) (N α h x : ℝ) :=
  {σ | limit ν α N h r x < budget β μ T (move o (box (wallRadius r N α h x)))
    (move o (box (trialRadius r N α h x))) (predictor β μ o r N α h x) σ}

variable (β) in
structure Prepared (ν μ η : State) (o : Site) (T J : Finset Site)
    (α K N h x : ℝ) (r : ℕ) (b : ℝ) : Prop where
  reference : Reference β ν μ (move o (box (wallRadius r N α h x)))
  trial : Wired β ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K
  inner : Wired β ν μ o (2 * Plan.Scale.radius r N x) (wallRadius r N α h x) K
  continuous : ∀ i, Continuous fun σ => predictor β μ o r N α h x σ i
  bound : ∀ σ i, |predictor β μ o r N α h x σ i| ≤ 1
  measurable : MeasurableSet (rejected β ν μ o T r N α h x)
  on : ∀ σ τ : SpinConfiguration 2, (∀ i ∈ J, σ i = τ i) →
    (σ ∈ rejected β ν μ o T r N α h x ↔ τ ∈ rejected β ν μ o T r N α h x)
  rare : η.toMeasure.real (rejected β ν μ o T r N α h x) ≤ b

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay
end
