module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror
import Mathlib.Tactic.Linarith

/-! Apply the scalar estimate to the true lattice divergence.
All fields and both appearances of the normalizing factor are at
the very same sampled visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set Real Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Quiet.Profile (Primitive)
open Thermal.Exclusion.Detection.Mixing (borel borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E → H} {U : H}
    {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {b : ℝ → ℝ} {t₀ c B : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℕ → Fin 3 → Observable} {A : ℕ → Observable}
    {T : Template b} {u : Ultrafilter ℕ} {C : Frame P (u : Filter ℕ)}

theorem primitive_mirror
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : Current.BoundedTwist)
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hc : 0 < c) (hB : 0 < B)
    (hp : ∀ᶠ n in atTop, Primitive ν (V n) (exp (z n).j) (atStep E (z n)) c B
      (z n).ν (Sample.size E (z n)) (A n))
    (hV : ∀ n, V n 2 = T.X (z n).j) (hu : (u : Filter ℕ) ≤ atTop)
    (h : Label C (fun n => terminal (z n).j) j J l p (stepReading E z A) 3 U)
    (hj : ∀ x, ‖j x‖ = ‖x‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in u, Shell.mirror ν (T.X (z n).j) (terminal (z n).j) ≤
      (4 / 3 * ‖Width.output J l p 1 U‖ + ε) * Sample.size E (z n) := by
  have ht : Tendsto (fun n => ((z n).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun n => (hz n).depth_le) hd).mono_left hu
  have hR : Tendsto (fun n => exp (z n).j / terminal (z n).j) u (𝓝 1) := by
    simpa only [Function.comp_apply, terminal, inv_div, inv_one] using
      (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp ht)).inv₀ one_ne_zero
  have hq := Width.terminal_shift ht 0
  simp only [add_zero, exp_zero] at hq
  have hg := h.gradient_bound hj h₀ (tendsto_terminal.comp ht) hR
    (primitive_price hz hd hv hc hp hB hu) hq hε
  have ha := gradient_compare hν h₀ hz hd hv hc hp hV hu one_pos hq
  filter_upwards [hg, ha.eventually_le_const (half_pos hε), ht.eventually T.bounded,
    ht.eventually (T.localize 1 one_pos)] with n hg' ha' hx hl
  let f := (Sample.size E (z n))⁻¹ • T.X (z n).j
  have hs : DependsOn f (box (initial 1 (z n).j) : Set Site) :=
    fun _ _ h' => congrArg ((Sample.size E (z n))⁻¹ * ·) (hl h')
  rw [dist_eq_norm] at ha'
  have hm := (norm_le_norm_sub_add _ _).trans (add_le_add ha' le_rfl)
  rw [borel_norm (hx.smul _) hs (by simp [initial]), norm_smul, norm_neg, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hm
  have hpos := (hz n).size_pos
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  rw [Shell.mirror_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div] at hm
  apply (div_le_iff₀ hpos).mp
  linarith only [hg', hm, hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
