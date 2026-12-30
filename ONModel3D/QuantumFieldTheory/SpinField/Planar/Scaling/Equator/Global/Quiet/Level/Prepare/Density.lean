module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The field read by a density that is a pointwise limit of windows below a
fixed multiple of the spherical weight. The reading depends only on the
density. Its mean square is the energy, and it is tame at that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Sphere (envelope envelope_integrable kernel_le)
open scoped Topology ENNReal

variable {μ : FieldLaw 2} {c Δ A B σ : ℝ} {F G : Point 2 → ℝ}

theorem powerKernel_measurable (Δ : ℝ) :
    Measurable fun x : Point 2 × Point 2 => Collision.powerKernel Δ x.1 x.2 := by
  unfold Collision.powerKernel Critical.Interaction.radius
  exact Measurable.pow_const (by fun_prop) _

theorem dominated_le (hΔ : 0 < Δ) (hF : ∀ x, |F x| ≤ A * Sphere.weight (3-Δ) x) (x : Point 2 × Point 2) :
    ‖Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2‖ ≤ A^2 * envelope Δ x := by
  have h₁ := (abs_nonneg _).trans (hF x.1)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (powerKernel_nonneg _ _ _)]
  calc _ ≤ (1 + ‖x.1-x.2‖ ^ (-(2*Δ))) * (A * Sphere.weight (3-Δ) x.1) * (A * Sphere.weight (3-Δ) x.2) :=
        mul_le_mul (mul_le_mul (kernel_le hΔ _ _) (hF _) (abs_nonneg _) (by positivity)) (hF _)
          (abs_nonneg _) (mul_nonneg (by positivity) h₁)
    _ = _ := by
      unfold envelope
      ring

theorem dominated_integrable (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hm : Measurable F)
    (hF : ∀ x, |F x| ≤ A * Sphere.weight (3-Δ) x) :
    Integrable fun x : Point 2 × Point 2 => Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2 :=
  ((envelope_integrable hΔ).const_mul (A^2)).mono'
    (((powerKernel_measurable Δ).mul (hm.comp measurable_fst)).mul (hm.comp measurable_snd)
      |>.aestronglyMeasurable) (.of_forall (dominated_le hΔ.1 hF))

/-- The energy is continuous under dominated pointwise convergence. -/
theorem energy_tendsto (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Point 2 → ℝ} (hm : ∀ i, Measurable (f i)) (hF : ∀ i x, |f i x| ≤ A * Sphere.weight (3-Δ) x)
    (hl : ∀ x, Tendsto (fun i => f i x) l (𝓝 (F x))) :
    Tendsto (fun i => energy Δ (f i)) l (𝓝 (energy Δ F)) :=
  tendsto_integral_filter_of_dominated_convergence (fun x => A^2 * envelope Δ x)
    (.of_forall fun i => (dominated_integrable hΔ (hm i) (hF i)).aestronglyMeasurable)
    (.of_forall fun i => .of_forall (dominated_le hΔ.1 (hF i)))
    ((envelope_integrable hΔ).const_mul _)
    (.of_forall fun x => ((hl x.1).const_mul _).mul (hl x.2))

/-- The value of a test as a square integrable variable. -/
def reading (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    Lp ℝ 2 μ.toMeasure := (value_mem hu f).toLp _

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)

theorem reading_ae (f : RealTest) : ⇑(reading hu f) =ᵐ[μ.toMeasure] value c f :=
  (value_mem hu f).coeFn_toLp

theorem norm_sq_eq (X : Lp ℝ 2 μ.toMeasure) : ‖X‖^2 = ∫ ω, X ω^2 ∂μ.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω => (sq _).symm)

theorem reading_sq (f : RealTest) : ‖reading hu f‖^2 = energy Δ f := by
  rw [norm_sq_eq, ← value_sq hu f]
  refine integral_congr_ae ?_
  filter_upwards [reading_ae hu f] with ω h
  rw [h]

theorem reading_sub (f g : RealTest) : reading hu f - reading hu g = reading hu (f-g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (reading hu f) (reading hu g),reading_ae hu f,reading_ae hu g,
    reading_ae hu (f-g)] with ω h h₁ h₂ h₃
  rw [h, Pi.sub_apply, h₁, h₂, h₃, value_sub]

/-- Windows below the spherical weight that converge pointwise. -/
structure Exhausts (Δ A : ℝ) (f : ℕ → RealTest) (F : Point 2 → ℝ) : Prop where
  window : ∀ n, Collision.Window (f n)
  le : ∀ n x, f n x ≤ A * Sphere.weight (3-Δ) x
  tendsto : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))

namespace Exhausts

variable {f g : ℕ → RealTest} (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

theorem abs_le (h : Exhausts Δ A f F) (n : ℕ) (x : Point 2) : |f n x| ≤ A * Sphere.weight (3-Δ) x := by
  rw [abs_of_nonneg ((h.window n).2 x)]
  exact h.le n x

include hΔ

theorem energy (h : Exhausts Δ A f F) : Tendsto (fun n => energy Δ (f n)) atTop (𝓝 (energy Δ F)) :=
  energy_tendsto hΔ (fun n => (f n).continuous.measurable) h.abs_le h.tendsto

/-- Two sequences for one density have readings that approach each other. -/
theorem close (h : Exhausts Δ A f F) (h' : Exhausts Δ B g F) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ‖reading hu (f (m i)) - reading hu (g (n i))‖) l (𝓝 0) := by
  have ht := energy_tendsto (A := A + B) (F := fun _ => 0) hΔ (l := l)
    (f := fun i => ⇑(f (m i) - g (n i))) (fun i => (f (m i) - g (n i)).continuous.measurable)
    (fun i x => (abs_sub _ _).trans ((add_le_add (h.abs_le _ x) (h'.abs_le _ x)).trans_eq
      (add_mul _ _ _).symm))
    (fun x => by
      rw [← sub_self (F x)]
      exact ((h.tendsto x).comp hm).sub ((h'.tendsto x).comp hn))
  have hz : Level.energy Δ (fun _ : Point 2 => (0:ℝ)) = 0 := by simp [Level.energy]
  rw [hz] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun i => ?_
  rw [reading_sub, ← reading_sq hu, Real.sqrt_sq (norm_nonneg _)]

theorem exists_limit (h : Exhausts Δ A f F) :
    ∃ X, Tendsto (fun n => reading hu (f n)) atTop (𝓝 X) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_)
  rw [← prod_atTop_atTop_eq]
  simp only [dist_eq_norm]
  exact h.close hu hΔ h tendsto_fst tendsto_snd

end Exhausts

/-- The variable X is the field read by the density F. -/
def DensityReads (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (F : Point 2 → ℝ)
    (X : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∃ (A : ℝ) (f : ℕ → RealTest), Exhausts Δ A f F ∧ Tendsto (fun n => reading hu (f n)) atTop (𝓝 X)

namespace DensityReads

variable {hu} {X Y : Lp ℝ 2 μ.toMeasure} (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
include hΔ

theorem unique (h : DensityReads hu F X) (h' : DensityReads hu F Y) : X = Y := by
  obtain ⟨A,f,hf,hX⟩ := h
  obtain ⟨B,g,hg,hY⟩ := h'
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (hX.sub hY).norm
    (hf.close hu hΔ hg tendsto_id tendsto_id)))

theorem limit (h : DensityReads hu F X) {f : ℕ → RealTest} (hf : Exhausts Δ A f F) :
    Tendsto (fun n => reading hu (f n)) atTop (𝓝 X) := by
  obtain ⟨Y,hY⟩ := hf.exists_limit hu hΔ
  rwa [h.unique hΔ ⟨A,f,hf,hY⟩]

theorem norm_sq (h : DensityReads hu F X) : ‖X‖^2 = energy Δ F := by
  obtain ⟨A,f,hf,hX⟩ := h
  exact tendsto_nhds_unique (hX.norm.pow 2) ((hf.energy hΔ).congr fun n => (reading_sq hu _).symm)

/-- The reading is tame at the scale of the energy. -/
theorem tame (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (h : DensityReads hu F X) (hσ : 0 < σ)
    (he : energy Δ F < σ^2) : Tame μ.toMeasure rate σ X := by
  obtain ⟨A,f,hf,hX⟩ := h
  obtain ⟨j,hj,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hf.energy hΔ).eventually (gt_mem_nhds he))
  refine Tame.limit (Z := fun n => value c (f (j (n+N)))) (fun n => ?_)
    (Lp.aestronglyMeasurable X) ?_
  · exact window_tame hu hm hσ (hf.window _) (hN _ ((Nat.le_add_left N n).trans (hj.id_le _))).le
  · filter_upwards [hl,ae_all_iff.mpr fun n => reading_ae hu (f (j n))] with ω h₁ h₂
    exact ((tendsto_add_atTop_iff_nat N).mpr h₁).congr fun n => h₂ _

end DensityReads
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
