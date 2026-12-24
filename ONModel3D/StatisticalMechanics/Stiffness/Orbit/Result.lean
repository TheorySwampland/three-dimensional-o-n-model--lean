module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Swirl
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Split
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Nonzero
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Planar
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Result
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Result
import ONModel3D.StatisticalMechanics.Stiffness.Spin.Result

/-! Rigidity of the plane prediction, continuity/orbit-score.md, (1), and
continuity/ordered-current.md, (5), for any number of components and any internal
plane which contains a unit axis `Y` orthogonal to the magnetization. The current of
the rotation in this plane, tested on the left side of the plane `x 0 = 0` and
without its spin part, has a prediction by the spins of the plane. Along every
macroscopic wave its slope converges in all finite orders to the constant
`(ρ - m₀²/A) ℓ b`, where `ℓ` is a boundary integral of the angle. The prediction is
orthogonal to all spin fields in the limit. The functional `ℓ` does not vanish for a
suitable current.

The proof follows the manuscript. The conditional weights of the plane are square
roots of density ratios, so the slope of the first variation of the half energy is
rigid. The two steps which use the Fourier transform along the plane are replaced
by the Helmholtz decomposition of smooth tests: `exists_even_potential` gives the
approximation of the current and `exists_sheet` the one of the spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (tendsto_natScale)
open Cut (natScale)
open Joint (angle jointField drift residual HasSystems HasSpinPair)
open Mark (Axes)
open Markov (level given)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The slope of the prediction of the residual current converges to the boundary
functional in every finite order, along all scales. -/
theorem tendsto_condSlope_pow {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {κ a : ℝ}
    (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ)
    (ha : HasSpinPair ν y a) (ha0 : 0 ≤ a) (hκ : κ ≤ Ward.contact β ν T T 0) (q : ℝ)
    {u : Fin 3 → RealTest} (hu : Joint.Compact u) {d : ℝ} (hd : d < 0) (hl : ∀ i, IsBelow d (u i))
    {b : RealTest} (hb : HasCompactSupport (⇑b)) {P : Scale → Finset PhaseDiagram.LatticeBond}
    (hP : ∀ r, Covers (P r) r b hb) {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun r => ∫ σ, |condSlope (observed N (level 0 0)) ν.toMeasure
      (first β (Ward.generator T hT) (P r) (angle r b hb))
      (jointField β T (magnetization ν) y r (residual q u)) (drift β T y r b (residual q u)) σ -
        (Ward.contact β ν T T 0 - κ - ⟪y, T (magnetization ν)⟫_ℝ * q) * trace u b| ^ p ∂ν.toMeasure)
          atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, -, h⟩ := exists_rigid hβ hν hT hS ha ha0 hκ q hu hd hl hb hP
  exact h _ (tendsto_slope_mean hβ hν hT hS ha q hu hd hl hb hP) p hp

section Plane

variable {E : Axes N} {e X Y : Spin N} {ρ A : ℝ} {u : Fin 3 → RealTest} {d : ℝ}

theorem plane_mean (hY : ⟪Y.val, magnetization ν⟫_ℝ = 0) :
    ⟪Y.val, planeRotation X Y (magnetization ν)⟫_ℝ = ⟪X.val, magnetization ν⟫_ℝ := by
  have h : planeRotation X Y (magnetization ν) = ⟪X.val, magnetization ν⟫_ℝ • Y.val -
    ⟪Y.val, magnetization ν⟫_ℝ • X.val := rfl
  rw [h, hY, zero_smul, sub_zero, real_inner_smul_right]
  simp

variable (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hm : 0 < spontaneousMagnetization N β)
  (he : magnetization ν = spontaneousMagnetization N β • e.val) (hY : ⟪Y.val, e.val⟫_ℝ = 0)
  (hρ : HasResponse β ν (planeRotation X Y) (planeRotation X Y) ρ) (hA : HasSpinAmplitude ν e A)
include hN hβ hν hm he hY hρ hA

/-- The lower bound of the response of a plane by the magnetization in it. -/
theorem plane_response_lower : ⟪X.val, magnetization ν⟫_ℝ ^ 2 ≤ ρ * A := by
  have hY' : ⟪Y.val, magnetization ν⟫_ℝ = 0 := by rw [he, real_inner_smul_right, hY, mul_zero]
  obtain ⟨G, hG, hl⟩ := hA Y.val Y.val
  have h1 : (A * (⟪Y.val, Y.val⟫_ℝ - ⟪Y.val, e.val⟫_ℝ * ⟪e.val, Y.val⟫_ℝ) : ℝ) = A := by
    rw [hY]
    simp
  rw [h1] at hl
  have h := ward_lower_of_skew hβ hν (hasTwistSymbols hN hβ hν) (hasSpinSymbols hβ hν)
    (planeRotation_skew X Y) hY' hρ ⟨G, hG, hl⟩ (Joint.amplitude_pos hN hβ hν hm he hA)
  rwa [plane_mean hY'] at h

/-- The plane prediction of the residual current is rigid. -/
theorem rigid_flow (hE : Pair.IsFrame E X Y) (hu : Joint.Compact u) (hd : d < 0)
    (hl : ∀ i, IsBelow d (u i)) : Pair.Rigid E ν (Pair.flow β ν X Y A u)
      fun b => (ρ - ⟪X.val, magnetization ν⟫_ℝ ^ 2 / A) * trace u b := by
  let T := planeRotation X Y
  have hT := planeRotation_skew X Y
  have hY' : ⟪Y.val, magnetization ν⟫_ℝ = 0 := by rw [he, real_inner_smul_right, hY, mul_zero]
  have hA0 := Joint.amplitude_pos hN hβ hν hm he hA
  have hρ0 : 0 ≤ ρ := by
    have h := (sq_nonneg _).trans (plane_response_lower hN hβ hν hm he hY hρ hA)
    exact nonneg_of_mul_nonneg_left h hA0
  have hS := Joint.hasSystems hβ hν hT hρ Y.val
  have ha := Joint.plane_spinPair hN hβ hν hm he hY hA
  have hκ : Ward.contact β ν T T 0 - ρ ≤ Ward.contact β ν T T 0 := sub_le_self _ hρ0
  let q := ⟪X.val, magnetization ν⟫_ℝ / A
  intro b hb
  choose P hP using fun r => exists_covers r b hb
  obtain ⟨C, K, M, D₂, h1, h2⟩ := exists_rigid hβ hν hT hS ha hA0.le hκ q hu hd hl hb hP
  have h3 := h2 _ (tendsto_slope_mean hβ hν hT hS ha q hu hd hl hb hP) 2 two_ne_zero
  have h4 : Ward.contact β ν T T 0 - (Ward.contact β ν T T 0 - ρ) -
      ⟪Y.val, T (magnetization ν)⟫_ℝ * q = ρ - ⟪X.val, magnetization ν⟫_ℝ ^ 2 / A := by
    rw [plane_mean hY']
    simp only [q]
    ring
  rw [h4] at h3
  let B := Ward.generator T hT
  refine ⟨fun R => rotation B (waveAngle b hb R), fun R => halfEnergy β (P (natScale R)),
    fun R => first β B (P (natScale R)) (angle (natScale R) b hb),
    fun R => second β B (P (natScale R)) (angle (natScale R) b hb) (angle (natScale R) b hb),
    fun R => third β B (P (natScale R)) (angle (natScale R) b hb) (angle (natScale R) b hb),
    fun R => fullEnergy N β (angle (natScale R) b hb),
    fun R => drift β T Y.val (natScale R) b (residual q u), fun R => D₂ (natScale R), C, K, M,
    fun R t σ => move_wave hE hb R t σ, ?_, h3.comp tendsto_natScale⟩
  filter_upwards [tendsto_natScale.eventually h1, eventually_ge_atTop 1] with R h5 hR
  rw [waveAngle_eq hb hR]
  exact h5

/-- The plane prediction of the residual current is orthogonal to the magnetic window. -/
theorem orthogonal_flow (hu : Joint.Compact u) (hd : d < 0) (hl : ∀ i, IsBelow d (u i)) :
    Pair.Orthogonal ν Y (Pair.flow β ν X Y A u) := by
  let T := planeRotation X Y
  have hT := planeRotation_skew X Y
  have hY' : ⟪Y.val, magnetization ν⟫_ℝ = 0 := by rw [he, real_inner_smul_right, hY, mul_zero]
  have hA0 := Joint.amplitude_pos hN hβ hν hm he hA
  have hS := Joint.hasSystems hβ hν hT hρ Y.val
  have ha := Joint.plane_spinPair hN hβ hν hm he hY hA
  intro g hg
  have h := tendsto_orthogonal hβ hν hT hS ha hA0 hu hd hl hg
  rw [plane_mean hY'] at h
  refine (h.comp tendsto_natScale).congr fun R => ?_
  refine integral_congr_ae ?_
  filter_upwards [cond_given (ν := ν) (level 0 0) (Joint.continuous_jointField (β := β) (T := T)
    (magnetization ν) Y.val (natScale R) (residual (⟪X.val, magnetization ν⟫_ℝ / A) u))] with σ h1
  have h2 := Joint.jointField_spin (β := β) (T := T) (y := Y.val) (magnetization ν) (natScale R) g
  change cond _ _ _ σ * jointField β T (magnetization ν) Y.val (natScale R) (Joint.spin g) σ =
    given ν (level 0 0) _ σ * Joint.spinField (magnetization ν) Y.val (natScale R) g σ
  rw [h1, h2]
  rfl

/-- Rigidity and orthogonality in the form used for the pairing. The boundary
functional `ℓ` is linear and bounded by the supremum of the angle on every cube. -/
theorem exists_flow_functional (hE : Pair.IsFrame E X Y) (hu : Joint.Compact u) (hd : d < 0)
    (hl : ∀ i, IsBelow d (u i)) : ∃ ℓ : RealTest →ₗ[ℝ] ℝ,
      (∀ b : RealTest, HasCompactSupport (⇑b) → ℓ b = trace u b) ∧ Pair.IsTrace ℓ ∧
      Pair.Rigid E ν (Pair.flow β ν X Y A u)
        (fun b => (ρ - ⟪X.val, magnetization ν⟫_ℝ ^ 2 / A) * ℓ b) ∧
      Pair.Orthogonal ν Y (Pair.flow β ν X Y A u) := by
  obtain ⟨ℓ, hℓ⟩ := exists_traceLinear hu
  refine ⟨ℓ, hℓ, fun M => ?_, fun b hb => ?_, orthogonal_flow hN hβ hν hm he hY hρ hA hu hd hl⟩
  · obtain ⟨C, hC⟩ := trace_le hu M
    refine ⟨C, fun b B hb hB => ?_⟩
    have hc : HasCompactSupport (⇑b) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Point 2) M) fun x hx => hb x ?_
      by_contra hn
      simp only [not_exists, not_lt] at hn
      exact hx (mem_closedBall_zero_iff.mpr
        ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr fun i => hn i))
    rw [hℓ b hc]
    exact hC b B hb hB
  · simp only [hℓ b hb]
    exact rigid_flow hN hβ hν hm he hY hρ hA hE hu hd hl b hb

/-- One current on the left side with a nonzero boundary functional. -/
theorem exists_flow_nonzero (hE : Pair.IsFrame E X Y) :
    ∃ (u : Fin 3 → RealTest) (ℓ : RealTest →ₗ[ℝ] ℝ), Joint.Compact u ∧
      (∃ d < 0, ∀ i, IsBelow d (u i)) ∧ (∃ b : RealTest, HasCompactSupport (⇑b) ∧ ℓ b ≠ 0) ∧
      Pair.IsTrace ℓ ∧ Pair.Rigid E ν (Pair.flow β ν X Y A u)
        (fun b => (ρ - ⟪X.val, magnetization ν⟫_ℝ ^ 2 / A) * ℓ b) ∧
      Pair.Orthogonal ν Y (Pair.flow β ν X Y A u) := by
  obtain ⟨u, b, hu, ⟨d, hd, hl⟩, hb, hne⟩ := exists_trace_ne
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := exists_flow_functional hN hβ hν hm he hY hρ hA hE hu hd hl
  exact ⟨u, ℓ, hu, ⟨d, hd, hl⟩, ⟨b, hb, by rwa [h1 b hb]⟩, h2, h3, h4⟩

end Plane

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
