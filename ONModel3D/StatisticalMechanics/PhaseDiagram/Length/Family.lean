module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orbit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Marked
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Align
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Interval

/-! The compact optimization argument of continuity/sphere.md (1)–(2)
on the space of ergodic Gibbs laws. Compactness and the marked pressure
inequality are separate inputs to the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open Set

abbrev Family (N : ℕ+) (β : ℝ) :=
  {ν : ProbabilityMeasure (SpinConfiguration N) // IsErgodicGibbsState β ν}

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

def familyLaw (ν : Family N β) : Measure (SpinConfiguration N) := ν.val.toMeasure

instance familyLaw_probability (ν : Family N β) : IsProbabilityMeasure (familyLaw ν) :=
  ν.val.property

def height (j : Fin N) (σ : SpinConfiguration N) : ℝ := (σ 0).val j

def coord (j : Fin N) (ν : Family N β) : ℝ := magnetization ν.val j

def radius (ν : Family N β) : ℝ := ‖magnetization ν.val‖

def reading (j : Fin N) (F : Polynomial ℝ) (ν : Family N β) : ℝ :=
  moment familyLaw (height j) (fun y => F.eval y) ν

theorem height_continuous (j : Fin N) : Continuous (height j) :=
  (EuclideanSpace.proj j).continuous.comp (continuous_spin N 0)

theorem height_le (j : Fin N) (σ : SpinConfiguration N) : |height j σ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (σ 0).val j).trans_eq (norm_eq_of_mem_sphere (σ 0))

theorem coord_continuous (j : Fin N) : Continuous (coord (β := β) j) :=
  (EuclideanSpace.proj j).continuous.comp ((continuous_magnetization N).comp continuous_subtypeVal)

theorem coord_eq_moment (j : Fin N) :
    coord (β := β) j = moment familyLaw (height j) id :=
  funext fun ν => magnetization_apply ν.val j

theorem reading_continuous (j : Fin N) (F : Polynomial ℝ) : Continuous (reading (β := β) j F) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, F.continuous.comp (height_continuous j)⟩ : C(SpinConfiguration N, ℝ))).comp
      continuous_subtypeVal

theorem radius_le (ν : Family N β) : radius ν ≤ spontaneousMagnetization N β :=
  norm_magnetization_le ν.property.2.1 ν.property.1

theorem coord_le_radius (j : Fin N) (ν : Family N β) : coord j ν ≤ radius ν :=
  (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (PiLp.norm_apply_le (magnetization ν.val) j))

def turn (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (ν : Family N β) : Family N β :=
  ⟨rotateLaw U ν.val,ergodic_rotate U ν.property⟩

theorem coord_turn (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (j : Fin N) (ν : Family N β) :
    coord j (turn U ν) = U (magnetization ν.val) j :=
  congrArg (fun x : SpinSpace N => x j) (magnetization_rotate U ν.val)

theorem radius_turn (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (ν : Family N β) :
    radius (turn U ν) = radius ν := by
  simp only [radius,turn,magnetization_rotate,LinearIsometryEquiv.norm_map]

theorem reading_turn {U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N} (hu : ∀ x, U x j = x j)
    (F : Polynomial ℝ) (ν : Family N β) :
    reading j F (turn U ν) = reading j F ν := by
  unfold reading moment familyLaw
  simp only [turn,rotateLaw,ProbabilityMeasure.toMeasure_map]
  have hF : Continuous (fun σ => F.eval (height j σ)) := F.continuous.comp (height_continuous j)
  rw [integral_map (rotateConfig U).measurable.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with σ
  exact congrArg (fun t => F.eval t) (hu (σ 0).val)

theorem exists_aligned (hij : i ≠ j) (ν : Family N β) {b : ℝ} (hb : 0 ≤ b)
    (hbr : b ≤ radius ν) : ∃ ρ : Family N β, coord j ρ = b ∧
      coord i ρ = Real.sqrt ((radius ν)^2 - b^2) ∧ radius ρ = radius ν := by
  obtain ⟨U,hU,hV⟩ := exists_align hij (magnetization ν.val) hb hbr
  exact ⟨turn U ν,(coord_turn U j ν).trans hU,(coord_turn U i ν).trans hV,radius_turn U ν⟩

theorem endpoint (hij : i ≠ j) {b : ℝ} (hb : 0 ≤ b) (hm : b ≤ spontaneousMagnetization N β) :
    ∃ ν : Family N β, coord j ν = b ∧
      coord i ν = Real.sqrt ((spontaneousMagnetization N β)^2 - b^2) ∧
      radius ν = spontaneousMagnetization N β := by
  obtain ⟨ν,hν,he⟩ := exists_ergodic_maximizer N β
  have hr : radius (⟨ν,hν⟩ : Family N β) = spontaneousMagnetization N β := he
  simpa only [hr] using exists_aligned hij (⟨ν,hν⟩ : Family N β) hb (hm.trans_eq hr.symm)

theorem exists_aligned_reading (hij : i ≠ j) (F : Polynomial ℝ) (ν : Family N β)
    {b : ℝ} (hb : coord j ν = b) :
    ∃ ρ : Family N β, coord j ρ = b ∧ coord i ρ = Real.sqrt ((radius ν)^2 - b^2) ∧
      reading j F ρ = reading j F ν := by
  obtain ⟨U,hU,hV⟩ := exists_align_fixed hij (magnetization ν.val)
  subst b
  exact ⟨turn U ν,(coord_turn U j ν).trans (hU _),(coord_turn U i ν).trans hV,
    reading_turn hU F ν⟩

def HasMarks (β : ℝ) (i j : Fin N) : Prop :=
  MarkedConcavity (familyLaw (N := N) (β := β)) (coord i) (height j)

variable [CompactSpace (Family N β)]

theorem HasMarks.concavity (hm : HasMarks β i j) (F : Polynomial ℝ) {b : ℝ}
    (hb : ∃ ν : Family N β, coord j ν = b) :
    ConcaveOn ℝ (Ioi 0) (fun t =>
      constrained (coord (β := β) i) (coord j) (reading j F) b (Real.sqrt t)) := by
  have hy := coord_continuous (β := β) j
  rw [coord_eq_moment j] at hy hb ⊢
  exact MarkedConcavity.constrained_sqrt hm F (height_continuous j).measurable (height_le j)
    (coord_continuous i) hy (reading_continuous j F) hb

theorem HasMarks.optimum (hm : HasMarks β i j) (hij : i ≠ j) (F : Polynomial ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hmx : b ≤ spontaneousMagnetization N β) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧ Tendsto g atTop (𝓝 (spontaneousMagnetization N β)) ∧
      ∀ x, 0 < x → ∃ ν : Family N β, coord j ν = b ∧
        x * coord i ν + reading j F ν = constrained (coord (β := β) i) (coord j) (reading j F) b x ∧
        coord i ν = Real.sqrt ((radius ν)^2 - b^2) ∧ radius ν = g x := by
  obtain ⟨ν,hν,hx,_⟩ := endpoint hij hb hmx
  refine exists_optimum_curve (coord_continuous i) (coord_continuous j)
    (reading_continuous j F) hb hmx ⟨ν,hν,hx⟩ ?_ ?_
    (fun ω hω => exists_aligned_reading hij F ω hω) (hm.concavity F ⟨ν,hν⟩)
  · intro ω hω
    exact ⟨hω ▸ coord_le_radius j ω,radius_le ω⟩
  · intro ω hω
    rw [← hω]
    exact (le_abs_self _).trans (abs_coord_le_sqrt hij (magnetization ω.val))

theorem HasMarks.interval (hm : HasMarks β i j) (hij : i ≠ j) {F : Polynomial ℝ}
    {b A : ℝ} (hb : 0 ≤ b) {q : Family N β} (hq : coord j q = b)
    (hs : A < reading j F q) (he : ∀ ν : Family N β, coord j ν = b →
      radius ν = spontaneousMagnetization N β → reading j F ν = A) :
    ∃ d < spontaneousMagnetization N β, ∀ l ∈ Ico d (spontaneousMagnetization N β),
      ∃ x > 0, ∃ ν : Family N β, coord j ν = b ∧
        x * coord i ν + reading j F ν = constrained (coord (β := β) i) (coord j) (reading j F) b x ∧
        coord i ν = Real.sqrt ((radius ν)^2 - b^2) ∧ radius ν = l :=
  exists_optimum_interval (hm.optimum hij F hb
    (hq.symm.le.trans ((coord_le_radius j q).trans (radius_le q)))) (fun ν _ => radius_le ν)
    hq hs he (fun x _ => le_constrained (coord_continuous i) (coord_continuous j)
      (reading_continuous j F) hq x)

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
