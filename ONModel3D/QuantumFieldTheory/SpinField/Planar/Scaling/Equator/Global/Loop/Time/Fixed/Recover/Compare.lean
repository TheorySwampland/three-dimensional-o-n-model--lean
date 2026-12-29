module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Read
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Tie the same angular readout to the junction pressure by applying
the radius and time test before the remaining aperture average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open UniqueCFT.Geometry (Observed angleWidth)

variable {S : Finset Sweep.Site → ℝ} {M a x E : ℝ} {ρ : ProbabilityMeasure ℝ}

private theorem width (c : ℝ) : (∫ _ in Icc (1/32:ℝ) (1/16), c) = (1/32:ℝ)*c := by
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num : (1/32:ℝ) ≤ 1/16),smul_eq_mul]
  norm_num

private theorem baseline_eq {R r : ℝ} (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2))
    (h : Gap (R+r) r) : baseline S R r =
      (Probe.impulse S R r - Probe.central S R r a) - longRim S a R r := by
  have he : 2*π*((R+r)/r)*Quiet.rimMean S R r a = longRim S a R r := by
    unfold Quiet.rimMean longRim angleWidth
    field_simp [h.pos.ne',pi_pos.ne']
    ring
  rw [baseline,Quiet.junction hs h ha,mul_sub,he]
  ring

private theorem test_split (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2))
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T s : ℝ) (n : ℕ) (x : ℝ) :
    Probe.test ρ T n s (read S x a) = (1/32:ℝ)*
      (Probe.test ρ T n s (fun R r => Probe.impulse S R r - Probe.central S R r a) -
        Probe.test ρ T n s (longRim S a)) +
      ∫ b in Icc (1/32:ℝ) (1/16), Probe.test ρ T n s (Quiet.shoulders S (exp x*b) a) := by
  let F (z : ℝ × ℝ) := Probe.impulse S (Probe.inner s z) (Probe.scale s z) -
    Probe.central S (Probe.inner s z) (Probe.scale s z) a
  let L (z : ℝ × ℝ) := longRim S a (Probe.inner s z) (Probe.scale s z)
  let G (z : ℝ × ℝ) := ∫ b in Icc (1/32:ℝ) (1/16),
    Quiet.shoulders S (exp x*b) a (Probe.inner s z) (Probe.scale s z)
  have hr := Probe.observed_scale ρ T s
  have hR := Probe.observed_inner hρ T s
  have hF : Observed (Probe.product ρ T) F :=
    (Probe.impulse_observed S hR hr).sub (Probe.central_observed hs hR hr ha.2)
  have hL : Observed (Probe.product ρ T) L := long_observed hs ha.2 hρ T s
  have hG : Observed (Probe.product ρ T) G := Quiet.observed_swap hs hρ ha.1 T s _ _ _
  have hi := (Quiet.shoulders_joint hs hρ ha.1 T s (exp x)
    (volume.restrict (Icc (1/32:ℝ) (1/16)))).integrable.prod_right_ae
  have heq : ∀ᵐ z ∂Probe.product ρ T,
      read S x a (Probe.inner s z) (Probe.scale s z) = (1/32:ℝ)*(F z-L z)+G z := by
    filter_upwards [Probe.gap hρ T s,hi] with z hz hzi
    rw [read,integral_add (integrable_const _) hzi,width,baseline_eq hs ha hz]
  have hscale : Probe.mean ρ T n (fun z => (1/32:ℝ)*(F z-L z)) =
      (1/32:ℝ)*(Probe.mean ρ T n F-Probe.mean ρ T n L) := by
    rw [← Probe.mean_sub hF hL]
    simp only [Probe.mean,mul_left_comm (Potential.cutoff T n _),integral_const_mul]
  calc
    Probe.test ρ T n s (read S x a) = Probe.mean ρ T n (fun z => (1/32:ℝ)*(F z-L z)+G z) :=
      integral_congr_ae (heq.mono fun z hz => congrArg (Potential.cutoff T n z.1 * ·) hz)
    _ = _ := by
      rw [Probe.mean_add ((Observed.const _ (1/32:ℝ)).mul (hF.sub hL)) hG,hscale,
        Quiet.swap hs hρ ha.1 T s n (1/32) (1/16) (exp x)]
      rfl

theorem test_compare (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2))
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T s : ℝ) (n : ℕ)
    (hc : ∀ u ∈ Icc (3*angleWidth) (π/2), ∀ b ∈ Icc (1/32:ℝ) (1/16),
      |Probe.test ρ T n s (Quiet.pointRim S u a) -
        Probe.test ρ T n s (Quiet.shoulders S (exp x*b) a)| ≤ E) :
    |Probe.test ρ T n s (read S x a) -
      (1/32:ℝ)*Probe.test ρ T n s (fun R r => Probe.impulse S R r - Probe.central S R r a)| ≤
      (1/32:ℝ)*E := by
  let F (b : ℝ) := Probe.test ρ T n s (Quiet.shoulders S (exp x*b) a)
  let q := Probe.test ρ T n s (longRim S a)
  have hw : (1/32:ℝ) ≤ 1/16 := by norm_num
  have hangle : 3*angleWidth ≤ π/2 := by unfold angleWidth; linarith only [pi_pos]
  have h₁ := test_rim hs ha hρ T s n
  have hbound (b : ℝ) (hb : b ∈ Icc (1/32:ℝ) (1/16)) : |F b-q| ≤ E := by
    have hf := abs_le.mp (hc _ ⟨le_rfl,hangle⟩ b hb)
    have hg := abs_le.mp (hc _ ⟨hangle,le_rfl⟩ b hb)
    change |Probe.test ρ T n s (Quiet.shoulders S (exp x*b) a) -
      Probe.test ρ T n s (longRim S a)| ≤ E
    exact abs_le.mpr ⟨by linarith only [h₁.2,hg.2],by linarith only [h₁.1,hf.1]⟩
  have hi : IntegrableOn F (Icc (1/32:ℝ) (1/16)) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hw).mp ?_
    simpa only [mul_div_cancel_left₀ _ (exp_pos x).ne'] using
      (Quiet.readable hs hρ ha.1 T s n (exp x*(1/32)) (exp x*(1/16))).comp_mul_left (c := exp x)
  have he : |∫ b in Icc (1/32:ℝ) (1/16), F b-q| ≤ (1/32:ℝ)*E := by
    rw [← Real.norm_eq_abs,← width]
    exact norm_integral_le_of_norm_le (integrable_const E) ((ae_restrict_mem measurableSet_Icc).mono
      fun b hb => by simpa only [Real.norm_eq_abs] using hbound b hb)
  rw [test_split hs ha hρ T s n x]
  rw [integral_sub hi (integrable_const q),width] at he
  convert he using 2
  dsimp only [F,q]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover
end
