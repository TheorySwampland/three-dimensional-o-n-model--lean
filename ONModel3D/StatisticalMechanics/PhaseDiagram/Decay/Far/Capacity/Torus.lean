module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Lattice
import Mathlib.Tactic

/-! The upper half of the capacity formula on the dyadic tori, steep/capacity.md (1): for a
fixed observed set the mean squares of the predictions of both components converge to the
mean square of the prediction in the boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Tensor (point corner)
open Duration (unit window push)
open Domination (link lookOn guessOn guess signal load)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean square of the prediction of the spin over a site by the spins over a finite set,
in both components of the plane. -/
def torusPrediction (i j : Fin N) (β : ℝ) (S : Finset Site) (x : Site) (k : ℕ) : ℝ :=
  let p := dyadicProjection k
  Stiffness.Predict.overlap (link β p) 0 (S.image p) (Stiffness.Predict.coord (Domination.pole i) (p x))
      (Stiffness.Predict.coord (Domination.pole i) (p x)) +
    Stiffness.Predict.overlap (link β p) 0 (S.image p) (Stiffness.Predict.coord (Domination.pole j) (p x))
      (Stiffness.Predict.coord (Domination.pole j) (p x))

theorem load_unit {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (p : Site →+ T) (x : Site)
    (e : SpinSpace N) : load (push p (unit x)) e = Stiffness.Predict.coord e (p x) := by
  funext η
  rw [load, Duration.push_unit, Finset.sum_eq_single_of_mem (p x) (Finset.mem_univ _)
    fun t _ ht => by rw [Pi.single_eq_of_ne ht, zero_mul], Pi.single_eq_same, one_mul]

/-- The mean square of one component of a prediction converges. -/
theorem tendsto_overlap (h : Threshold.BoundaryState β ν) {S : Finset Site} {x : Site} (hx : x ∉ S)
    {e : SpinSpace N} (he : ‖e‖ = 1) : Tendsto (fun k => Stiffness.Predict.overlap
      (link β (dyadicProjection k)) 0 (S.image (dyadicProjection k))
        (Stiffness.Predict.coord e (dyadicProjection k x))
          (Stiffness.Predict.coord e (dyadicProjection k x))) atTop
      (𝓝 (∫ σ, (ν.toMeasure[signal (unit x) e |
        MeasurableSpace.comap (lookOn S) inferInstance]) σ ^ 2 ∂ν.toMeasure)) := by
  have h1 := Domination.tendsto_guessOn (w := unit x) h (B := S) (fun z hz => by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz)]
    exact hx) he (s := fun _ => 1) continuous_const
  simp only [one_mul] at h1
  refine h1.congr' ((eventually_injOn_dyadic S).mono fun k hk => ?_)
  have hc : Continuous fun σ : SpinConfiguration N =>
      guessOn β (dyadicProjection k) S (unit x) e (lookOn S σ) ^ 2 :=
    ((guessOn β (dyadicProjection k) S (unit x) e).continuous.comp
      (Domination.continuous_lookOn S)).pow 2
  dsimp only
  rw [Domination.integral_torus hc, Stiffness.Predict.overlap]
  refine congrArg _ (funext fun η => ?_)
  rw [Domination.guessOn_look hk, guess, load_unit, sq]

/-- The mean square of a complex prediction by its components. -/
theorem integral_prediction (S : Finset Site) (x : Site) :
    ∫ σ, ‖(ν.toMeasure[fun σ => coord i j (σ x) |
      MeasurableSpace.comap (lookOn S) inferInstance]) σ‖ ^ 2 ∂ν.toMeasure =
      ∫ σ, (ν.toMeasure[signal (unit x) (Domination.pole i) |
        MeasurableSpace.comap (lookOn S) inferInstance]) σ ^ 2 ∂ν.toMeasure +
      ∫ σ, (ν.toMeasure[signal (unit x) (Domination.pole j) |
        MeasurableSpace.comap (lookOn S) inferInstance]) σ ^ 2 ∂ν.toMeasure := by
  have hf : Continuous fun σ : SpinConfiguration N => coord i j (σ x) :=
    (QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord i j).comp (continuous_apply _)
  have hi : Integrable (fun σ : SpinConfiguration N => coord i j (σ x)) ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have e0 (σ : SpinConfiguration N) : coord i j (σ x) =
      (signal (unit x) (Domination.pole i) σ : ℂ) + Complex.I * (signal (unit x) (Domination.pole j) σ : ℂ) := by
    rw [← Domination.window_eq, Duration.window_unit]
  have hre := Complex.reCLM.comp_condExp_comm (m := MeasurableSpace.comap (lookOn S) inferInstance) hi
  have him := Complex.imCLM.comp_condExp_comm (m := MeasurableSpace.comap (lookOn S) inferInstance) hi
  have e1 : Complex.reCLM ∘ (fun σ : SpinConfiguration N => coord i j (σ x)) =
      signal (unit x) (Domination.pole i) := by
    funext σ
    simp [e0 σ]
  have e2 : Complex.imCLM ∘ (fun σ : SpinConfiguration N => coord i j (σ x)) =
      signal (unit x) (Domination.pole j) := by
    funext σ
    simp [e0 σ]
  rw [e1] at hre
  rw [e2] at him
  have hM (e : SpinSpace N) : Integrable (fun σ => (ν.toMeasure[signal (unit x) e |
      MeasurableSpace.comap (lookOn S) inferInstance]) σ ^ 2) ν.toMeasure :=
    (((Domination.continuous_signal (unit x) e).memLp_of_hasCompactSupport
      (.of_compactSpace _)).condExp one_le_two).integrable_sq
  rw [← integral_add (hM _) (hM _)]
  refine integral_congr_ae ?_
  filter_upwards [hre, him] with σ h1 h2
  rw [← h1, ← h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

/-- The upper half of the capacity formula on the tori. -/
theorem torus_capacity (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) {l u : Fin 3 → ℝ} {y : Space} {ψ : Space → ℝ} {O : Set Space}
    (hO : IsOpen O) (hB : {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆ O) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hy : y ∉ closure O) (he : ∀ x ∈ O, ψ x = ‖x - y‖⁻¹) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, ∀ S : Finset Site,
      (∀ x ∈ S, ∀ k, l k ≤ point R x k ∧ point R x k ≤ u k) → corner R y ∉ S ∧
        ∀ᶠ k in atTop, torusPrediction i j β S (corner R y) k ≤
          axial i j ν R * ((4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) + ε) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (2 / r)
  filter_upwards [capacity hN h hij hq l u y ψ O hO hB hψ hc hy he (ε / 2) (half_pos hε),
    eventually_ge_atTop R₀, eventually_ge_atTop 1] with R h1 h2 h3 S hS
  have hR : (0:ℝ) < R := by exact_mod_cast h3
  have hx : corner R y ∉ S := fun hx => by
    have h4 : point R (corner R y) ∈ closure O := subset_closure (hB (hS _ hx))
    refine hball (mem_ball_iff_norm.mpr ((Tensor.norm_corner_le h3 y).trans_lt ?_)) h4
    have h5 : 2 / r < R := hR₀.trans_le (by exact_mod_cast h2)
    rw [div_lt_iff₀ hr] at h5
    rw [div_lt_iff₀ hR]
    linarith
  refine ⟨hx, ?_⟩
  have h6 := (tendsto_overlap h hx (e := Domination.pole i) (by simp [Domination.pole])).add
    (tendsto_overlap h hx (e := Domination.pole j) (by simp [Domination.pole]))
  rw [← integral_prediction S (corner R y)] at h6
  have hg := (Growth.profile h hij).pos R
  refine (h6.eventually (gt_mem_nhds (lt_of_le_of_lt (h1 S hS) ?_))).mono fun k hk => hk.le
  exact mul_lt_mul_of_pos_left (by linarith) hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
