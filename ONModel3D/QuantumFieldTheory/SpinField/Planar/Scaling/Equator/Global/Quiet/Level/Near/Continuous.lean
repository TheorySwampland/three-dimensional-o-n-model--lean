module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity at fixed strength from the monotonicity of relative
entropy on the disk and its complementary disk. No derivative in
the radius of an entropy is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Critical.Interaction Filter MeasureTheory Metric Real Set
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time.Light.Plane (origin_norm nested_le)
open scoped Topology

def charge (F : ℝ → ℝ) (Δ T r : ℝ) : ℝ :=
  π * (1 - cos r)^2 / (2 * sin r) * (2 * Δ / (3*π) * (T * deriv F T))

abbrev interval : Set ℝ := Icc (2/5:ℝ) (11/5)

theorem in_arc {r : ℝ} (hr : r ∈ interval) : r ∈ Ioo 0 π :=
  ⟨by linarith only [hr.1],by linarith only [hr.2,pi_gt_three]⟩

theorem arc_reflect {r : ℝ} (hr : r ∈ Ioo 0 π) : π-r ∈ Ioo 0 π :=
  ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩

theorem charge_continuous (F : ℝ → ℝ) (Δ T : ℝ) : ContinuousOn (charge F Δ T) (Ioo 0 π) := by
  unfold charge
  refine ((continuousOn_const.mul ((continuousOn_const.sub continuous_cos.continuousOn).pow 2)).div
    (continuousOn_const.mul continuous_sin.continuousOn) ?_).mul continuousOn_const
  exact fun _ hr => (mul_pos two_pos (sin_pos_of_pos_of_lt_pi hr.1 hr.2)).ne'

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ T : ℝ}

theorem excess_continuous (hΩ : ‖G.vacuum‖ = 1) (hx : ‖ξ T‖ = 1)
    (hp : ∀ b : ℝ, 0 < b →
      Prepares (planeNet G.net (ball 0 b)) G.vacuum (ξ T) (diskCost Δ b * T^4))
    (hh : ∀ r ∈ interval, excess G ξ F Δ T r = excess G ξ F Δ T (π-r)) :
    ContinuousOn (excess G ξ F Δ T) interval := by
  let f := excess G ξ F Δ T
  let g := charge F Δ T
  let k := fun r => g (π-r)
  have hm {r s : ℝ} (hr : r ∈ Ioo 0 π) (hs : s ∈ Ioo 0 π) (hrs : r ≤ s) :
      f s - f r ≤ g s - g r := by
    have h (r : ℝ) (hr : r ∈ Ioo 0 π) : r/2 ∈ Ioo (-(π/2)) (π/2) :=
      ⟨by linarith only [hr.1,hr.2],by linarith only [hr.2]⟩
    have hb : 0 < 2 * tan (s/2) := mul_pos two_pos
      (tan_pos_of_pos_of_lt_pi_div_two (half_pos hs.1) (h _ hs).2)
    have hl := mul_le_mul_of_nonneg_left
      (strictMonoOn_tan.monotoneOn (h _ hr) (h _ hs) (by linarith only [hrs])) zero_le_two
    have h₁ := Relative.relative_mono (planeNet_monotone G.net (ball_subset_ball hl)) hx hΩ
      (Refined.Dual.prepared_finite hΩ hx (hp _ hb))
    unfold f g excess charge
    linarith only [h₁]
  have h₀ (r s) (hr : r ∈ interval) (hs : s ∈ interval) (hrs : r ≤ s) :
      |f s - f r| ≤ |g s - g r| + |k s - k r| := by
    have h₁ := hm (in_arc hr) (in_arc hs) hrs
    have h₂ := hm (arc_reflect (in_arc hs)) (arc_reflect (in_arc hr)) (sub_le_sub_left hrs π)
    refine abs_sub_le_iff.mpr ⟨h₁.trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))),?_⟩
    rw [show f r = f (π-r) from hh _ hr,show f s = f (π-s) from hh _ hs]
    have h₃ := le_abs_self (k r - k s)
    rw [abs_sub_comm] at h₃
    exact h₂.trans (h₃.trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hg : ContinuousOn g interval := (charge_continuous _ _ _).mono fun _ => in_arc
  have hk : ContinuousOn k interval := (charge_continuous _ _ _).comp
    (continuousOn_const.sub continuousOn_id) fun _ hr => arc_reflect (in_arc hr)
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨δ,hδ,h₁⟩ := Metric.continuousWithinAt_iff.mp (hg r hr) _ (half_pos he)
  obtain ⟨η,hη,h₂⟩ := Metric.continuousWithinAt_iff.mp (hk r hr) _ (half_pos he)
  refine ⟨min δ η,lt_min hδ hη,fun s hs hsr => ?_⟩
  have hh' : |f s - f r| ≤ |g s - g r| + |k s - k r| := by
    rcases le_total r s with h|h
    · exact h₀ r s hr hs h
    rw [abs_sub_comm (f _),abs_sub_comm (g _),abs_sub_comm (k _)]
    exact h₀ s r hs hr h
  rw [Real.dist_eq]
  have he' := add_lt_add (h₁ hs (lt_min_iff.mp hsr).1) (h₂ hs (lt_min_iff.mp hsr).2)
  rw [Real.dist_eq,Real.dist_eq,add_halves] at he'
  exact hh'.trans_lt he'

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ F Δ => ∀ᶠ T in atTop,
      ContinuousOn (excess G ξ F Δ T) interval) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have h := MirrorCap.mirror hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hg := prepares_source hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  filter_upwards [h,eventually_ge_atTop 1] with T hT h₁
  exact excess_continuous (origin_norm hν (nested_le U hW) (ht.mono_left hu))
    (Sphere.vector_norm r hν hS hp ha hl hd hu (nested_le U hW) ht (fun n => Real.exp_neg (t n)) T)
    (hg T h₁) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
