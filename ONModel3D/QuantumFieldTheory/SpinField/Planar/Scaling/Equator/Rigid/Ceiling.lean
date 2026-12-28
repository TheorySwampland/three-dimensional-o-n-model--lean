module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shell
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each mass contributes a half-line in energy. After dilating the
Fourier window, change variables inside that half-line. Its moving
lower endpoint gives the sharp upper bound on the density derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η s t : ℝ} {m : Measure ℝ} {w : ℝ → ℝ}

private theorem forward (x : ℝ) :
    MeasurePreserving (fun y => x + y) (volume.restrict (Ioi 0))
      (volume.restrict (Ioi x)) := by
  have h := (measurePreserving_add_left volume x).restrict_preimage
    (measurableSet_Ioi (a := x))
  rwa [show (fun y => x + y) ⁻¹' Ioi x = Ioi 0 by ext; simp] at h

private theorem tail_contraction (h : ∀ y, 0 < w y) (hst : s ≤ t) {x : ℝ}
    (hx : 0 ≤ x) (hi : IntegrableOn (fun y => w (s + Real.log (x + y))) (Ioi (0 : ℝ))) :
    Real.exp (t - s) * (∫ y in Ioi (0 : ℝ), w (t + Real.log (x + y))) ≤
      ∫ y in Ioi (0 : ℝ), w (s + Real.log (x + y)) := by
  let g := fun u z => w (u + Real.log z)
  let b := Real.exp (t - s)
  have hb : 0 < b := Real.exp_pos _
  have hu : x ≤ b * x := le_mul_of_one_le_left hx
    (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hst))
  have hm (f : ℝ → ℝ) := (forward x).integral_comp (measurableEmbedding_addLeft x) f
  have hg : IntegrableOn (g s) (Ioi x) :=
    ((forward x).integrable_comp_emb (measurableEmbedding_addLeft x)).mp hi
  have he : (∫ y in Ioi x, g t y) = ∫ y in Ioi x, g s (b * y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hp := hx.trans_lt (mem_Ioi.mp hy)
    dsimp only [g, b]
    rw [Real.log_mul hb.ne' hp.ne', Real.log_exp]
    congr 1
    ring
  change b • (∫ y in Ioi (0 : ℝ), g t (x + y)) ≤ ∫ y in Ioi (0 : ℝ), g s (x + y)
  rw [hm (g t), hm (g s), he, integral_comp_mul_left_Ioi' (g s) x hb]
  exact setIntegral_mono_set hg (ae_of_all _ fun _ => (h _).le)
    (ae_of_all _ fun _ hz => Ioi_subset_Ioi hu hz)

theorem shell_contraction [SFinite m] (hm : ∀ᵐ x ∂m, 0 ≤ x) (h : Spectrum (shell m) w) (hst : s ≤ t) :
    Real.exp (t - s) * square (shell m) w t ≤ square (shell m) w s := by
  let F := fun u (z : ℝ × ℝ) => w (u + Real.log (z.1 + z.2))
  let V := volume.restrict (Ioi (0 : ℝ))
  have hn : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  have hi (u) : Integrable (F u) (m.prod V) := (h.finite u).comp_measurable hn
  have he (u) : square (shell m) w u = ∫ x, (∫ y, F u (x, y) ∂V) ∂m := by
    rw [← integral_prod _ (hi u)]
    exact integral_map hn.aemeasurable
      (h.smooth.continuous.measurable.comp (measurable_const.add Real.measurable_log)).aestronglyMeasurable
  rw [he, he, ← integral_const_mul]
  refine integral_mono_ae ((hi t).integral_prod_left.const_mul _) (hi s).integral_prod_left ?_
  filter_upwards [hm, (hi s).prod_right_ae] with x hx hix
  exact tail_contraction h.positive hst hx hix

theorem profile_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hg : Growth ν η)
    (h : Spectrum (axialSpectrum μ) w) (hd : Differentiable ℝ (profile (axialSpectrum μ) w))
    (s : ℝ) : deriv (profile (axialSpectrum μ) w) s ≤ 2 := by
  obtain ⟨m, hm⟩ := mass_law hν hS hp hμ hg
  rw [axialSpectrum_eq_shell hν hS hp hμ hm] at h hd ⊢
  have := hm.locallyFinite
  have ha : Antitone (fun u => profile (shell m) w u - 2 * u) := by
    intro a b hab
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (h.square_pos b))
      (shell_contraction hm.nonneg h hab)
    rw [Real.log_mul (Real.exp_pos _).ne' (h.square_pos _).ne', Real.log_exp] at hh
    unfold profile
    linarith only [hh]
  have hh := ha.deriv_nonpos (x := s)
  have hu := ((hd s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul 2)).deriv
  change deriv (profile (shell m) w - fun y => 2 * y) s ≤ 0 at hh
  rw [hu, mul_one] at hh
  exact sub_nonpos.mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
