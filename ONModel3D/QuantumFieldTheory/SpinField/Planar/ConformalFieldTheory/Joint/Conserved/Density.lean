module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Charge

/-! # Flux through a sphere in the limit of a finite rule

The sphere avoids every insertion, so all configurations met by the flux
lie in one compact set of distinct points. The integral therefore passes
to the limit when one spectator is replaced by magnetic pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff
open MeasureTheory Set

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Type*} {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ} {s : Label} {c : κ → Label}
  {φ : κ → Point 2 → Point 2 → ℝ} {p : Point 2} {r : ℝ}

/-- The flux at the point with unit normal N of the sphere about p. -/
def surface (G : SeparatedKernel 2 L ℝ) (c : κ → L) (φ : κ → Point 2 → Point 2 → ℝ)
    (l : Fin n → L) (x : Config 2 n) (p : Point 2) (r : ℝ) (N : Point 2) : ℝ :=
  ∑ k, φ k (p + r • N) N * G (n+1) (Fin.cons (c k) l) (Fin.cons (p + r • N) x)

/-- The flux read by radial projection in the ball. -/
def density (G : SeparatedKernel 2 L ℝ) (c : κ → L) (φ : κ → Point 2 → Point 2 → ℝ)
    (l : Fin n → L) (x : Config 2 n) (p : Point 2) (r : ℝ) (y : Point 2) : ℝ :=
  surface G c φ l x p r ((radius y)⁻¹ • y)

/-- The unit sphere in the Euclidean metric. -/
def sphere : Set (Point 2) := {N | radius N = 1}

theorem sphere_compact : IsCompact sphere := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq Stress.Geometry.continuous_radius continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Point 2)) (r := 1)).subset fun N hN => ?_)
  rw [mem_closedBall_zero_iff]
  exact (Current.Insertion.radius_ge N).trans (le_of_eq hN)

theorem normal_mem {y : Point 2} (hy : y ≠ 0) : (radius y)⁻¹ • y ∈ sphere := by
  rcases Current.Assembly.unit_cases y with h | h
  · rcases smul_eq_zero.mp h with h | h
    · have h₀ : ‖y‖ ≤ 0 := (Current.Insertion.radius_ge y).trans (inv_eq_zero.mp h).le
      exact (hy (norm_le_zero_iff.mp h₀)).elim
    · exact (hy h).elim
  · exact h

theorem sphere_injective {x : Config 2 n} (hx : Injective x) (hr : 0 < r)
    (ha : ∀ i, radius (x i - p) ≠ r) {N : Point 2} (hN : N ∈ sphere) :
    Injective (Fin.cons (p + r • N) x : Config 2 (n+1)) := by
  refine Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => ha i ?_, hx⟩
  rw [hi, add_sub_cancel_left, Stress.Geometry.radius_smul hr.le, show radius N = 1 from hN,
    mul_one]

theorem ball_finite (r : ℝ) : volume {y : Point 2 | radius y < r} ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : Point 2)) (r := r)).ne
    (measure_mono fun y hy => mem_ball_zero_iff.mpr
      ((Current.Insertion.radius_ge y).trans_lt hy))

theorem surface_continuous (hs : IsSplit Δ Bj Bt P Q G)
    (hφ : ∀ k, Continuous fun q : Point 2 × Point 2 => φ k q.1 q.2) (l : Fin n → Label)
    {x : Config 2 n} (hx : Injective x) (hr : 0 < r) (ha : ∀ i, radius (x i - p) ≠ r) :
    ContinuousOn (surface G c φ l x p r) sphere := by
  have hu : Continuous fun N : Point 2 => p + r • N :=
    continuous_const.add (continuous_const_smul r)
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
    ((hφ k).comp (hu.prodMk continuous_id)).continuousOn ?_
  refine (hs.smooth (n+1) (Fin.cons (c k) l)).continuousOn.comp
    (Continuous.continuousOn ?_) fun N hN => sphere_injective hx hr ha hN
  exact hu.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_const

/-- The projected flux is integrable for every word. -/
theorem density_integrable (hs : IsSplit Δ Bj Bt P Q G)
    (hφ : ∀ k, Continuous fun q : Point 2 × Point 2 => φ k q.1 q.2) (l : Fin n → Label)
    {x : Config 2 n} (hx : Injective x) (hr : 0 < r) (ha : ∀ i, radius (x i - p) ≠ r) :
    IntegrableOn (density G c φ l x p r) {y | radius y < r} := by
  have hc := surface_continuous (c := c) hs hφ l hx hr ha
  obtain ⟨C, hC⟩ := sphere_compact.exists_bound_of_continuousOn hc
  have hb : MeasurableSet {y : Point 2 | radius y < r} :=
    (isOpen_lt Stress.Geometry.continuous_radius continuous_const).measurableSet
  have hd : MeasurableSet ({y : Point 2 | radius y < r} \ {0}) := hb.diff (measurableSet_singleton 0)
  have hn : ContinuousOn (fun y : Point 2 => (radius y)⁻¹ • y) ({y | radius y < r} \ {0}) := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ Stress.Geometry.continuous_radius.continuousOn
      fun y hy h => ?_) continuousOn_id
    have h₁ : (radius y)⁻¹ * radius y = 1 := by
      have h₂ := normal_mem hy.2
      rwa [sphere, mem_ofPred_eq, Stress.Geometry.radius_smul
        (inv_nonneg.mpr (Current.Assembly.radius_nonneg y))] at h₂
    rw [h, mul_zero] at h₁
    exact zero_ne_one h₁
  have hi : IntegrableOn (density G c φ l x p r) ({y | radius y < r} \ {0}) := by
    refine IntegrableOn.of_bound
      (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ball_finite r) (measure_mono sdiff_subset)))
      ((hc.comp hn fun y hy => normal_mem hy.2).aestronglyMeasurable hd) C ?_
    filter_upwards [ae_restrict_mem hd] with y hy using hC _ (normal_mem hy.2)
  exact hi.congr_set_ae (sdiff_null_ae_eq_self (measure_singleton (0 : Point 2))).symm

/-- Two families with equal words at all points of the sphere have the same flux. -/
theorem density_integral_congr {L' : Type*} {G : SeparatedKernel 2 L ℝ}
    {H : SeparatedKernel 2 L' ℝ} {c : κ → L} {c' : κ → L'} {l : Fin n → L} {l' : Fin n → L'}
    {x x' : Config 2 n} (h : ∀ N ∈ sphere, ∀ k,
      G (n+1) (Fin.cons (c k) l) (Fin.cons (p + r • N) x) =
        H (n+1) (Fin.cons (c' k) l') (Fin.cons (p + r • N) x')) :
    ∫ y in {y : Point 2 | radius y < r}, density G c φ l x p r y =
      ∫ y in {y : Point 2 | radius y < r}, density H c' φ l' x' p r y := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [volume.ae_ne (0 : Point 2)] with y hy
  exact Finset.sum_congr rfl fun k _ => by rw [h _ (normal_mem hy) k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
