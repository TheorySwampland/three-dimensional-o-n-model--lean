module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Gain

/-! The position and all magnetic variables on one finite box. The close
region vanishes by its power gain and the far region by dominated convergence.
Every coincidence is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry Stress.Insertion
open Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B h t q : ℝ} {G : Mixed}
  {v : Point 2} {n : ℕ} {L : Set (Point 2)}

/-- Lebesgue measure on the box of positions and spectators. -/
def boxLaw (L : Set (Point 2)) (n : ℕ) : Measure (Point 2 × Config 2 n) :=
  ((volume : Measure (Point 2)).restrict L).prod
    ((volume : Measure (Config 2 n)).restrict (Set.univ.pi fun _ => L))

theorem boxLaw_eq (L : Set (Point 2)) (n : ℕ) : boxLaw L n =
    (volume : Measure (Point 2 × Config 2 n)).restrict (L ×ˢ Set.univ.pi fun _ => L) :=
  Measure.prod_restrict _ _

theorem ae_box {P : Point 2 × Config 2 n → Prop} (h : ∀ᵐ w, P w) : ∀ᵐ w ∂boxLaw L n, P w := by
  rw [boxLaw_eq]
  exact ae_restrict_of_ae h

theorem measurable_joint_envelope (Δ q : ℝ) (n : ℕ) :
    Measurable fun w : Point 2 × Config 2 n => envelope Δ q w.1 w.2 := by
  have hp := measurable_pole (q * 2)
  have hm : Measurable fun w : Point 2 × Config 2 n =>
      marks (fun x => pole (q * 2) (x - w.1)) w.2 := by
    unfold marks
    fun_prop
  exact hm.mul ((orderedWeight_measurable Δ n).ennreal_ofReal.pow_const q)

theorem envelope_box (hΔ : 0 < Δ) (hq : 1 ≤ q) (hs : q * (2 + Δ) < 3)
    (hL : volume L ≠ ⊤) (n : ℕ) :
    ∫⁻ w, envelope Δ q w.1 w.2 ∂boxLaw L n ≠ ⊤ := by
  obtain ⟨C, hC, hc⟩ := envelope_integral hΔ hq hs hL n
  rw [boxLaw, lintegral_prod _ (measurable_joint_envelope Δ q n).aemeasurable]
  refine ((lintegral_mono fun p => hc p).trans_lt ?_).ne
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top hC.lt_top hL.lt_top

/-- The close configurations with their position. -/
def closePairs (t h : ℝ) (n : ℕ) : Set (Point 2 × Config 2 n) :=
  {w | w.2 ∈ closeSet t h w.1}

theorem closePairs_measurable (t h : ℝ) (n : ℕ) : MeasurableSet (closePairs t h n) := by
  have hi (i : Fin n) : IsOpen {w : Point 2 × Config 2 n | radius (w.2 i - w.1) < t * h} :=
    isOpen_lt (continuous_radius.comp (by fun_prop)) continuous_const
  have he : closePairs t h n = ⋃ i, {w | radius (w.2 i - w.1) < t * h} := by
    ext w
    simp [closePairs, closeSet]
  rw [he]
  exact (isOpen_iUnion hi).measurableSet

theorem pair_measurable (hl : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hh : 0 < h) (hv : radius v = 1) (l : Fin n → Fin 2) :
    AEStronglyMeasurable fun w : Point 2 × Config 2 n => pair K Δ B h v w.1 l w.2 := by
  have hc : Continuous fun w : Point 2 × Config 2 n => ends h v w.1 w.2 := by
    refine Continuous.finCons (A := fun _ : Fin (n + 2) => Point 2) (by fun_prop) ?_
    exact Continuous.finCons (A := fun _ : Fin (n + 1) => Point 2) (by fun_prop) continuous_snd
  let U := {w : Point 2 × Config 2 n | Function.Injective (ends h v w.1 w.2)}
  have hU : IsOpen U := (Stress.Fixed.Construction.isOpen_injective_config (n + 2)).preimage hc
  have hm : ∀ᵐ w : Point 2 × Config 2 n, w ∈ U :=
    (Measure.ae_prod_iff_ae_ae hU.measurableSet).mpr
      (.of_forall fun p => ae_injective_ends hh hv p n)
  have hw (a : Fin (n + 2) → Fin 2) :
      ContinuousOn (fun w : Point 2 × Config 2 n => K (n + 2) a (ends h v w.1 w.2)) U :=
    (hl.separated _ a).1.continuousOn.comp hc.continuousOn fun _ hw => hw
  have hf : ContinuousOn (fun w : Point 2 × Config 2 n => pair K Δ B h v w.1 l w.2) U :=
    continuousOn_const.mul ((hw (word 0 1 l)).sub (hw (word 1 0 l)))
  have h := hf.aestronglyMeasurable (μ := volume) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at h

/-- The close part of the local norm, integrated also over its position. -/
theorem close_box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hv : radius v = 1)
    (hq : 1 ≤ q) (hq' : q * (2 * Δ) < 3) (ht : 0 ≤ t) (hL : volume L ≠ ⊤)
    (l : Fin n → Fin 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∫⁻ w, (closePairs t h n).indicator (fun w => ‖pair K Δ B h v w.1 l w.2‖ₑ ^ q) w
        ∂boxLaw L n ≤ C * ENNReal.ofReal (h ^ (3 - 2 * q)) := by
  obtain ⟨C, hC, hc⟩ := close_integral hν hS hl B hv hq hq' ht hL n
  refine ⟨C * volume L, ENNReal.mul_ne_top hC hL, fun h hh h1 => ?_⟩
  have hN := closePairs_measurable t h n
  have hm : AEMeasurable ((closePairs t h n).indicator
      fun w => ‖pair K Δ B h v w.1 l w.2‖ₑ ^ q) (boxLaw L n) := by
    rw [boxLaw_eq]
    exact ((pair_measurable hl B hh hv l).restrict.eNorm.pow_const q).indicator hN
  have hs (p : Point 2) : MeasurableSet (closeSet (n := n) t h p) :=
    hN.preimage measurable_prodMk_left
  rw [boxLaw, lintegral_prod _ hm]
  calc
    _ ≤ ∫⁻ _p in L, C * ENNReal.ofReal (h ^ (3 - 2 * q)) := by
      refine lintegral_mono fun p => ?_
      change (∫⁻ y in Set.univ.pi (fun _ : Fin n => L), (closeSet t h p).indicator
        (fun y => ‖pair K Δ B h v p l y‖ₑ ^ q) y) ≤ _
      rw [lintegral_indicator (hs p), Measure.restrict_restrict (hs p), Set.inter_comm]
      exact hc h hh h1 p l
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
