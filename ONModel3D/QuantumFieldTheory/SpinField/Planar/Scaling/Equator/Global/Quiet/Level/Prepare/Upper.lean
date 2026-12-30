module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Densities on the open upper half space that are smooth there and stay
below a multiple of the spherical weight. Cutoffs near the plane and at
infinity give windows inside the half space. A smooth factor between zero
and one splits the field of the density into two fields of this kind. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Recovery.Strong.Magnetic (info info_le)
open scoped Topology ContDiff

variable {μ : FieldLaw 2} {c Δ A : ℝ} {F φ : Point 2 → ℝ}

/-- A smooth density on the half space below a multiple of the weight. -/
structure Upper (d A : ℝ) (F : Point 2 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F future
  nonneg : ∀ x, 0 ≤ F x
  le : ∀ x, F x ≤ A * Sphere.weight d x

/-- The cutoff at height one over n and radius of order the root of n. -/
def curb (n : ℕ) (x : Point 2) : ℝ :=
  smoothTransition ((n:ℝ) + 1 - radius x ^ 2) * smoothTransition (n * x 0 - 1)

theorem curb_smooth (n : ℕ) : ContDiff ℝ ∞ (curb n) :=
  (smoothTransition.contDiff.comp (contDiff_const.sub Sphere.smooth_radius)).mul
    (smoothTransition.contDiff.comp (by fun_prop))

theorem curb_nonneg (n : ℕ) (x : Point 2) : 0 ≤ curb n x :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem curb_le (n : ℕ) (x : Point 2) : curb n x ≤ 1 :=
  (mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _) (smoothTransition.nonneg _)
    zero_le_one).trans_eq (one_mul 1)

theorem curb_zero {n : ℕ} {x : Point 2} (h : n * x 0 ≤ 1) : curb n x = 0 := by
  rw [curb, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), mul_zero]

theorem curb_far {n : ℕ} {x : Point 2} (h : (n:ℝ) + 1 ≤ radius x ^ 2) : curb n x = 0 := by
  rw [curb, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul]

theorem curb_eventually {x : Point 2} (hx : x ∈ future) : ∀ᶠ n : ℕ in atTop, curb n x = 1 := by
  have h : 0 < x 0 := hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x ^ 2),
    (tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop 2] with n ha hb
  rw [curb, smoothTransition.one_of_one_le (by linarith only [ha]),
    smoothTransition.one_of_one_le (by linarith only [hb]), mul_one]

namespace Upper

variable {d : ℝ}

theorem cut_smooth (h : Upper d A F) (n : ℕ) : ContDiff ℝ ∞ fun x => F x * curb n x := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge 0 (x 0) with hx | hx
  · have ho : IsOpen (future : Set (Point 2)) := isOpen_lt continuous_const (continuous_apply 0)
    exact (h.smooth.contDiffAt (ho.mem_nhds hx)).mul (curb_smooth n).contDiffAt
  · have he : (fun x => F x * curb n x) =ᶠ[𝓝 x] fun _ => 0 := by
      have ho : IsOpen {y : Point 2 | n * y 0 < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds (show n * x 0 < 1 from
        (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hx).trans_lt one_pos)] with y hy
      rw [curb_zero (show (n:ℝ) * y 0 ≤ 1 from le_of_lt hy), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem cut_compact (F : Point 2 → ℝ) (n : ℕ) : HasCompactSupport fun x => F x * curb n x := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h' => hx ?_)
  have hh := sq_nonneg (radius x - 1)
  dsimp only
  rw [curb_far (by nlinarith only [h',hh,(n.cast_nonneg : (0:ℝ) ≤ n)]), mul_zero]

variable (h : Upper d A F)

/-- The cut density as a test. -/
def cut (n : ℕ) : RealTest := (cut_compact F n).toSchwartzMap (h.cut_smooth n)

theorem cut_apply (n : ℕ) (x : Point 2) : h.cut n x = F x * curb n x := rfl

theorem cut_support (n : ℕ) : tsupport ⇑(h.cut n) ⊆ future := by
  have hs : tsupport ⇑(h.cut n) ⊆ {x : Point 2 | 1 ≤ n*x 0} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (by fun_prop))
    change 1 ≤ n*x 0
    exact le_of_not_gt fun hx' => hx (by rw [cut_apply, curb_zero hx'.le, mul_zero])
  intro x hx
  have he : 1 ≤ n*x 0 := hs hx
  exact show 0 < x 0 from pos_of_mul_pos_right (one_pos.trans_le he) (Nat.cast_nonneg _)

end Upper

theorem Upper.exhaust (h : Upper (3-Δ) A F) : Exhausts Δ A h.cut (future.indicator F) where
  window n := ⟨Upper.cut_compact F n,fun x => mul_nonneg (h.nonneg x) (curb_nonneg n x)⟩
  le n x := (mul_le_of_le_one_right (h.nonneg x) (curb_le n x)).trans (h.le x)
  tendsto x := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ future
    · filter_upwards [curb_eventually hx] with n hn
      rw [indicator_of_mem hx, Upper.cut_apply, hn, mul_one]
    · refine .of_forall fun n => ?_
      have hz : (n:ℝ) * x 0 ≤ 1 :=
        (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.mp hx)).trans zero_le_one
      change _ = F x * curb n x
      rw [indicator_of_notMem hx, curb_zero hz, mul_zero]

/-- A smooth factor between zero and one. -/
theorem Upper.mul {d : ℝ} (h : Upper d A F) (hs : ContDiffOn ℝ ∞ φ future) (h₀ : ∀ x, 0 ≤ φ x)
    (h₁ : ∀ x, φ x ≤ 1) : Upper d A fun x => F x * φ x where
  smooth := h.smooth.mul hs
  nonneg x := mul_nonneg (h.nonneg x) (h₀ x)
  le x := (mul_le_of_le_one_right (h.nonneg x) (h₁ x)).trans (h.le x)

theorem Upper.cut_sub {d : ℝ} (h : Upper d A F) (h' : Upper d A fun x => F x * φ x)
    (h'' : Upper d A fun x => F x * (1 - φ x)) (n : ℕ) : h.cut n - h'.cut n = h''.cut n := by
  ext x
  rw [sub_apply, Upper.cut_apply, Upper.cut_apply, Upper.cut_apply]
  ring

variable (hu : Stress.UnitCovariance (μ.map fun w => c • w) Δ) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
include hΔ

theorem Upper.reads (h : Upper (3-Δ) A F) : ∃ X, DensityReads hu (future.indicator F) X := by
  obtain ⟨X,hX⟩ := h.exhaust.exists_limit hu hΔ
  exact ⟨X,A,h.cut,h.exhaust,hX⟩

variable {hu} {X V : Lp ℝ 2 μ.toMeasure}

/-- The reading of a density of the half space is read there. -/
theorem DensityReads.measurable_future (h : Upper (3-Δ) A F) (hX : DensityReads hu (future.indicator F) X) :
    AEStronglyMeasurable[info future] X μ.toMeasure := by
  refine (isClosed_aestronglyMeasurable (info_le future)).mem_of_tendsto
    (hX.limit hΔ h.exhaust) (.of_forall fun n => ?_)
  refine ⟨_,Measurable.stronglyMeasurable ?_,reading_ae hu _⟩
  let g := fun _ : Point 2 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  exact measurable_const.mul (Recovery.Strong.Magnetic.evaluate (f := componentTest 0 (h.cut n))
    ((Upper.cut_compact F n).smul_right (f' := g))
    ((tsupport_smul_subset_left ⇑(h.cut n) g).trans (h.cut_support n)))

/-- The remainder after a smooth factor is the field of the other part. -/
theorem DensityReads.split (h : Upper (3-Δ) A F) (hs : ContDiffOn ℝ ∞ φ future) (h₀ : ∀ x, 0 ≤ φ x)
    (h₁ : ∀ x, φ x ≤ 1) (hX : DensityReads hu (future.indicator F) X)
    (hV : DensityReads hu (future.indicator fun x => F x * φ x) V) :
    DensityReads hu (future.indicator fun x => F x * (1 - φ x)) (X - V) := by
  have h' := h.mul hs h₀ h₁
  have h'' := h.mul (φ := fun x => 1 - φ x) (contDiffOn_const.sub hs) (fun x => sub_nonneg.mpr (h₁ x))
    fun x => sub_le_self _ (h₀ x)
  refine ⟨A,h''.cut,h''.exhaust,?_⟩
  refine ((hX.limit hΔ h.exhaust).sub (hV.limit hΔ h'.exhaust)).congr fun n => ?_
  rw [reading_sub, h.cut_sub h' h'']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
