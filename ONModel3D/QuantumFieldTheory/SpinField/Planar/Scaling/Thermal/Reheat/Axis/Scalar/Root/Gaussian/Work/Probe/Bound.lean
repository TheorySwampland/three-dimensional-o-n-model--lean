module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel

/-! One moment bound for the ordinary and external channels at every temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets)
open Chain.Marked (span height radial)
open Response.Probe (Bounds FiniteMoment)
open Equator.Trace.Source.Local.Report.External (signal moving channel radialPrice rate budget rate_pos one_le_budget extend)

variable {β : ℝ}
variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing}
    {n m : ℕ} {h : ℝ}

theorem channel_controlled (hν : Detect.Row β ν)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample)
    (i : Site) (d : Option Posterior.Axis) (j : Fin 2) :
    Posterior.Controlled ν (Signal.rate (Grid.Net.variancePrice W N.k))
      (max 2 (Grid.Net.variancePrice W N.k)) (Response.Root.channel N b w W ν i d j) :=
  Detect.Mesh.Grid.Window.controlled_channel W hν N.hk (N.length_four b)
    (Mesh.Height.level_mem N.k N.D (Nets.side w b).1.2 i).2 (Or.inl rfl) w.1
    (N.point w (b,i)) d j

theorem ordinary_moment (hν : Detect.Row β ν)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample)
    (n : ℕ) (h L : ℝ) :
    FiniteMoment ν (Response.Root.ordinary N b w W ν n h L) := by
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W N.k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hi (i d j) := (channel_controlled hν W N b w i d j).window (Signal.rate_pos _) hB
  constructor
  · exact fun i => hi i.1 none i.2
  · exact fun i d j => (Posterior.Window.const ν (Chain.cost h⁻¹ d)).mul (hi i (some d) j)

theorem ordinary_bounds (hν : Detect.Row β ν) (hh : 0 < h)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample) (n : ℕ) (L : ℝ) :
    let D := Grid.Net.variancePrice W N.k
    Bounds ν h (Signal.rate D) (max 2 D) (Response.Root.ordinary N b w W ν n h L) := by
  intro D
  constructor
  · exact fun j => channel_controlled hν W N b w j.1 none j.2
  · intro i d c
    have he : Chain.cost h d * Chain.cost h⁻¹ d = 1 := by
      simp only [Chain.cost]
      split
      · exact mul_inv_cancel₀ hh.ne'
      · simp
    change Controlled ν _ _ (Chain.cost h d • Chain.cost h⁻¹ d •
      Response.Root.channel N b w W ν i.val (some d) c)
    rw [smul_smul, he, one_smul]
    exact channel_controlled hν W N b w i (some d) c

theorem radial_bound (hν : Detect.Row β ν)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 4 ≤ span n h) (hb : height ν z n h ≤ 2)
    (x : Point 2) (d : Fin 2) :
    Posterior.Controlled ν (Signal.rate radialPrice) (max 2 radialPrice)
      (h ^ 4 • signal z (mesh n) h x d) ∧
    ∀ v : Label, Posterior.Controlled ν (Signal.rate radialPrice) (max 2 radialPrice)
      (Chain.cost h v • h ^ 4 • moving z (mesh n) h x v d) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (‖(n : ℝ) • x‖ + span n h / 2)
  have hc (v : Option Label) := Detect.Mesh.Grid.Window.controlled_channel radial hν le_rfl hℓ hb
    (r := r) (μ := ν) (Or.inl rfl) 1 ((n : ℝ) • x) v d
  constructor
  · rw [← initial hν hn hh hℓ x d hr.le]
    simp only [Chain.Variation.Plan.signal, Chain.Marked.probePlan, Chain.Variation.Plan.center,
      channel, Chain.Marked.external, ite_true, zero_add]
    exact hc none
  rintro ⟨b, i⟩
  by_cases h₀ : b = 0
  · subst b
    rw [← axis_eq hν hn hh hℓ x d i hr, Chain.Marked.axis, smul_smul]
    have he : h * ((n : ℝ) / span n h) = 1 / 64 := by unfold span; field_simp
    simp only [Chain.cost, Chain.Variation.Plan.ratio, Chain.Marked.probePlan,
      Chain.Variation.Plan.center, channel, Chain.Marked.external, ite_true, zero_add, he]
    have ht := hc (some (0, i))
    exact ht.of_abs_le (Signal.rate_pos _).le le_rfl le_rfl
      (ht.measurable.const_smul _) fun σ => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
  have hz : moving z (mesh n) h x (b, i) d = 0 := by
    funext σ
    simp [moving, Response.Probe.moving, h₀]
  rw [hz, smul_zero, smul_zero]
  exact controlled_zero ν _ ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))

theorem bounds (hν : Detect.Row β ν)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 4 ≤ span n h) (hb : height ν z n h ≤ 2)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample)
    (Q : ℝ) (x : Fin m → Point 2) :
    Bounds ν h (rate W N.k) (budget W N.k)
      (extend (Response.Root.ordinary N b w W ν n h Q) z (mesh n) h x) := by
  have ht := ordinary_bounds hν hh W N b w n Q
  have hp := (rate_pos W N.k).le
  have he := radial_bound hν hn hh hℓ hb
  constructor
  · rintro ⟨i|i,d⟩
    · exact (ht.signal (i,d)).weaken hp (min_le_left ..) (le_max_left ..)
    · exact (he (x i) d).1.weaken hp (min_le_right ..) (le_max_right ..)
  rintro (i|i) v d
  · exact (ht.velocity i v d).weaken hp (min_le_left ..) (le_max_left ..)
  · exact ((he (x i) d).2 v).weaken hp (min_le_right ..) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External
end
