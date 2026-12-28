module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Monotone

/-! Common exponential and second moment bounds for the measured
spin channels. Obtain these from the actual finite radial window,
uniformly in the number and positions of the magnetic marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Chain.Marked (span height radial)
open Response.Probe (Bounds)
open Mesh.Root (Nets)

variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing}
    {n m : ℕ} {h : ℝ}

def radialPrice := Grid.Net.variancePrice radial 4

theorem radial_bound (hν : IsFreeBoundaryState betaChi ν)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 4 ≤ span n h) (hb : height ν z n h ≤ 2)
    (x : Point 2) (d : Fin 2) :
    Posterior.Controlled ν (Signal.rate radialPrice) (max 2 radialPrice)
      (h ^ 4 • signal z (mesh n) h x d) ∧
    ∀ v : Label, Posterior.Controlled ν (Signal.rate radialPrice) (max 2 radialPrice)
      (Chain.cost h v • h ^ 4 • moving z (mesh n) h x v d) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (‖(n : ℝ) • x‖ + span n h / 2)
  have hc (v : Option Label) := radial.controlled_channel hν le_rfl hℓ hb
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

def rate (W : Grid.Window) (k : ℕ) :=
  min (Signal.rate (Grid.Net.variancePrice W k)) (Signal.rate radialPrice)

def budget (W : Grid.Window) (k : ℕ) :=
  max (max 2 (Grid.Net.variancePrice W k)) (max 2 radialPrice)

theorem rate_pos (W : Grid.Window) (k : ℕ) : 0 < rate W k :=
  lt_min (Signal.rate_pos _) (Signal.rate_pos _)

theorem one_le_budget (W : Grid.Window) (k : ℕ) : 1 ≤ budget W k :=
  (by norm_num : (1 : ℝ) ≤ 2).trans
    ((le_max_left _ _).trans (le_max_left _ _))

theorem bounds (hν : IsFreeBoundaryState betaChi ν)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 4 ≤ span n h) (hb : height ν z n h ≤ 2)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample)
    (Q : ℝ) (x : Fin m → Point 2) :
    Bounds ν h (rate W N.k) (budget W N.k)
      (extend (Response.Root.ordinary N b w W ν n h Q) z (mesh n) h x) := by
  have ht := Response.Probe.ordinary_bounds hν hh W N b w n Q
  have hp := (rate_pos W N.k).le
  have he := radial_bound hν hn hh hℓ hb
  constructor
  · rintro ⟨i|i,d⟩
    · exact (ht.signal (i,d)).weaken hp (min_le_left ..) (le_max_left ..)
    · exact (he (x i) d).1.weaken hp (min_le_right ..) (le_max_right ..)
  rintro (i|i) v d
  · exact (ht.velocity i v d).weaken hp (min_le_left ..) (le_max_left ..)
  · exact ((he (x i) d).2 v).weaken hp (min_le_right ..) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
