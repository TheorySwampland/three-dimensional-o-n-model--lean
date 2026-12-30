module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Midpoint
import Mathlib.Tactic.Positivity

/-! The physical terminal system yields the midpoint test for peak
width. The system can be selected independently on each realizing
sequence and no uniform exterior radius is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Critical NonGaussian Filter Set Stress.Fixed MeasureTheory Real
open Selection.Observation.Estimate.Discrete (Raw signal)
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {V : ℝ → Raw}
    {T : Template (signal V)} {α κ ξ t₀ K β : ℝ}
    {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F : Set Z}

/-- At each limiting peak the integer mirrors determine a radial norm
with common comparison cost and zero displacement. -/
theorem Normalized.radial_norm {f : ℝ → ℝ} {T : Template f} {t a : ℕ → ℝ}
    {u : Ultrafilter ℕ} (h : Normalized T t a) (hμ : IsFreeBoundaryState betaChi μ)
    (hu : (u : Filter ℕ) ≤ atTop) (R : Model u (terminal ∘ t))
    {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ i in atTop, c ≤ Shell.mirror μ (T.X (t i)) (terminal (t i)) / a i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ g : ℝ → ℝ, RadialNorm (fun i v =>
      Shell.mirror μ (T.X (t (k i))) (terminal (t (k i)+v)) / a (k i))
        (1 + exp 1 ^ 5 * 3 ^ 10) 0 g := by
  obtain ⟨x,hx,hread,_,hB⟩ := h.orbit hu R.evolution R.system Current.bounded_twist
  let M (i : ℕ) (v : ℝ) := Shell.mirror μ (T.X (t i)) (terminal (t i+v)) / a i
  let g (v : ℝ) := ‖x (exp v)‖
  let m (v : ℝ) := ‖output R.J R.l R.p (exp v) (x (exp v))‖
  have hlim (v : ℝ) : Tendsto (fun i => M i v) u (𝓝 (m v)) :=
    h.mirror_limit hμ hu R.evolution.norm (exp_pos v) (hread _ (exp_pos v))
      (terminal_shift (h.top.mono_left hu) v)
  have hp : 0 < m 0 := by
    refine hc.trans_le (ge_of_tendsto (hlim 0) ?_)
    simpa only [M,add_zero] using hm.filter_mono hu
  have hh := R.evolution.heats
  have hd (v : ℝ) : g v ≤ exp 1 ^ 5 * 3 ^ 10 * m ⌈v⌉ := by
    have hv : exp (⌈v⌉:ℝ) ≤ exp 1 * exp v := by
      rw [← exp_add,add_comm]
      exact exp_le_exp.mpr (Int.ceil_lt_add_one v).le
    rw [mul_assoc]
    exact (hx.growth hh hB (exp_pos v) (exp_le_exp.mpr (Int.le_ceil v)) hv).trans
      (mul_le_mul_of_nonneg_left (hx.output_lower hh hB (exp_pos _)) (by positivity))
  obtain ⟨k,hk,hk'⟩ := select_radial (M := M) (m := m) (g := g) hu
    (show 0 < exp 1 ^ 5 * 3 ^ 10 by positivity) (fun z => hlim z)
    (fun v => h.mirror_order hμ (Int.le_ceil v)) (fun _ => norm_nonneg _) hp
    (output_le hh _ _) (hx.log_convex hh) hd
  exact ⟨k,hk,g,hk'⟩

/-- The terminal system at the limiting laws implies uniform peak width. -/
theorem balanced_of_system (hμ : IsFreeBoundaryState betaChi μ)
    (h : Table V T α κ ξ t₀ K) (hβ : 0 < β) (hβξ : β < ξ)
    (hr : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ s) atTop (𝓝 P) →
      ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧ Nonempty (Model u (terminal ∘ s))) :
    Balanced μ T Y F t₀ β := by
  obtain ⟨c,hc,hunit⟩ := h.peak_unit hμ Current.bounded_twist hβ hβξ
  refine balanced_of_radial (show 0 < 1 + exp 1 ^ 5 * 3 ^ 10 by positivity) le_rfl ?_
  intro ν hν s hs hp he P hP hl
  obtain ⟨u,hu,⟨R⟩⟩ := hr s hs P hP hl
  exact (peak h hβ hβξ hν hs hp he).radial_norm hμ hu R hc
    ((hs.eventually hunit).mono fun i hi => hi _ hν.1 hν.2 (hp i) (he i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
