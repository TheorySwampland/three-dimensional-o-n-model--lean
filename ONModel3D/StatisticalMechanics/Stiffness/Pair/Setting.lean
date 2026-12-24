module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Family
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Blend
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Window.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Result
import Mathlib.Tactic.Linarith

/-! The lattice current without its spin part as the reading of the rough cuts. Its
moments and those of the magnetic window are bounded, and a family of rough cuts with
all budgets exists for it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (IsAligned)
open Cut (extent inset predict IsMixture IsWindow natScale)
open Joint (residual)
open Mark (Axes)
open Orbit (IsBelow)
open QFTInfra.Foundation (Point)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β ρ A : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {e X Y : Spin N}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ}

/-- The axes at the angles of 45 degrees to X. -/
def frame (X Y : Spin N) (h : ⟪X.val, Y.val⟫_ℝ = 0) : Axes N where
  p := (Real.sqrt 2)⁻¹ • (X.val - Y.val)
  q := (Real.sqrt 2)⁻¹ • (X.val + Y.val)
  norm_p := by
    have hX : ‖X.val‖ = 1 := mem_sphere_zero_iff_norm.mp X.property
    have hY : ‖Y.val‖ = 1 := mem_sphere_zero_iff_norm.mp Y.property
    have h1 : ‖X.val - Y.val‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), @norm_sub_sq_real, h, hX, hY]
      norm_num
    rw [norm_smul, h1, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  norm_q := by
    have hX : ‖X.val‖ = 1 := mem_sphere_zero_iff_norm.mp X.property
    have hY : ‖Y.val‖ = 1 := mem_sphere_zero_iff_norm.mp Y.property
    have h1 : ‖X.val + Y.val‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), @norm_add_sq_real, h, hX, hY]
      norm_num
    rw [norm_smul, h1, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  orthogonal := by
    have hX : ‖X.val‖ = 1 := mem_sphere_zero_iff_norm.mp X.property
    have hY : ‖Y.val‖ = 1 := mem_sphere_zero_iff_norm.mp Y.property
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm X.val Y.val, h, hX, hY]
    norm_num

theorem isFrame_frame (h : ⟪X.val, Y.val⟫_ℝ = 0) : IsFrame (frame X Y h) X Y := ⟨rfl, rfl⟩

/-- Both axes have the same positive mean if Y is orthogonal to the magnetization. -/
theorem isAligned_frame (h : IsFrame E X Y) (hY : ⟪Y.val, magnetization ν⟫_ℝ = 0)
    (hX : 0 < ⟪X.val, magnetization ν⟫_ℝ) : IsAligned E ν := by
  have hp : ⟪E.p, magnetization ν⟫_ℝ = (Real.sqrt 2)⁻¹ * ⟪X.val, magnetization ν⟫_ℝ := by
    rw [h.first, real_inner_smul_left, inner_sub_left, hY, sub_zero]
  have hq : ⟪E.q, magnetization ν⟫_ℝ = (Real.sqrt 2)⁻¹ * ⟪X.val, magnetization ν⟫_ℝ := by
    rw [h.second, real_inner_smul_left, inner_add_left, hY, add_zero]
  exact ⟨by rw [hp]; positivity, by rw [hp, hq]⟩

/-- Rough cuts with all budgets for one window with a rigid prediction. -/
theorem exists_cuts (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hE : IsFrame E X Y)
    (hw : IsWindow ν F) (hr : Rigid E ν F ℓ)
    (hF : ∃ K, ∀ᶠ R in atTop, ∫ σ, F R σ ^ 4 ∂ν.toMeasure ≤ K) :
    ∃ (K : Site → SpinConfiguration N → ℝ) (w : ℝ → ℕ → Finset Site → ℝ) (C : ℝ)
      (D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ), Cuts β E ν F ℓ K w C D V ∧
        (∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R)) ∧
        (∀ᶠ R in atTop, Continuous (F R)) ∧ ∀ᶠ R in atTop, DependsOn (F R) {x | x 0 < 0} := by
  obtain ⟨Cf, -, hgood⟩ := Cut.exists_good hβ hν (Cut.patchBound (Cut.two_le_of_axes E) hβ hν) hw
  have h8 : (1/8 : ℝ) ∈ Set.Ioo (0:ℝ) (1/4) := ⟨by norm_num, by norm_num⟩
  have hl : ∀ᶠ R in atTop, DependsOn (F R) {x | x 0 < 0} := (hgood _ h8).mono fun R h => h.left
  obtain ⟨w, K, hmix, hK, hcut⟩ := hasCut hβ hν ha
  obtain ⟨C, hC⟩ := hcut F hw
  choose! D hD using fun ε hε => (hC ε hε).1
  choose! V hV using fun ε hε => (hC ε hε).2.2
  have hC0 : 0 ≤ C := by
    obtain ⟨R, hR⟩ := (hD _ h8).close.exists
    have h1 : 0 ≤ C * (1/8) := (integral_nonneg fun σ => sq_nonneg _).trans hR
    linarith
  refine ⟨K, w, C, D, V, ⟨hK, hC0, hD, hV, fun M b hb => ?_⟩, hmix,
    (hgood _ h8).mono fun R h => h.continuous, hl⟩
  obtain ⟨C', hC', h1⟩ := exists_pairing hβ hν hE hr hF hl hmix (C₀ := C)
    (fun ε hε => (hC ε hε).2.1) hb
  refine ⟨C', hC', fun ε hε => ?_⟩
  filter_upwards [h1 ε hε, (hV ε hε).rotation] with R h2 h3
  exact h2 _ h3

variable (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hm : 0 < spontaneousMagnetization N β)
  (he : magnetization ν = spontaneousMagnetization N β • e.val) (hY : ⟪Y.val, e.val⟫_ℝ = 0)
  (hA : HasSpinAmplitude ν e A)

include hβ hν in
/-- The current without its spin part is an admissible window. -/
theorem isWindow_flow {u : Fin 3 → RealTest} (hu : Joint.Compact u) {d : ℝ} (hd : d < 0)
    (hl : ∀ i, IsBelow d (u i)) : IsWindow ν (flow β ν X Y A u) := by
  refine Cut.isWindow_jointField hβ hν (planeRotation_skew X Y) Y.val (Joint.compact_residual _ hu)
    fun a => ?_
  have h1 : Function.support (residual (⟪X.val, magnetization ν⟫_ℝ / A) u a) ⊆ {z : Point 2 | z 0 ≤ d} := by
    intro z hz
    by_contra hn
    exact hz (Orbit.below_residual hl _ a z (not_le.mp hn))
  exact (closure_minimal h1 (isClosed_le (continuous_apply 0) continuous_const)).trans
    fun z (hz : z 0 ≤ d) => hz.trans_lt hd

include hN hβ hν hm he hY hA in
/-- Even moments of the current without its spin part. -/
theorem exists_flow_moment (hρ : HasResponse β ν (planeRotation X Y) (planeRotation X Y) ρ)
    {u : Fin 3 → RealTest} (hu : Joint.Compact u) (p : ℕ) :
    ∃ k, ∀ᶠ R in atTop, ∫ σ, flow β ν X Y A u R σ ^ p ∂ν.toMeasure ≤ k := by
  obtain ⟨k, -, hk⟩ := Orbit.exists_moment_bound
    (Joint.hasSystems hβ hν (planeRotation_skew X Y) hρ Y.val)
    (Joint.plane_spinPair hN hβ hν hm he hY hA)
    (Joint.compact_residual (⟪X.val, magnetization ν⟫_ℝ / A) hu) p
  exact ⟨k, Compact.tendsto_natScale.eventually hk⟩

include hN hβ hν hm he hY hA in
/-- The second moment of the magnetic window. -/
theorem exists_window_moment (g : RealTest) :
    ∃ k, ∀ᶠ R : ℕ in atTop, ∫ σ, window ν Y g R σ ^ 2 ∂ν.toMeasure ≤ k := by
  have h := (Joint.plane_spinPair hN hβ hν hm he hY hA) g g
  refine ⟨A * newtonPair g g + 1, ?_⟩
  filter_upwards [Compact.tendsto_natScale.eventually (h.eventually (eventually_le_nhds
    (lt_add_one _)))] with R hR
  simp only [window, sq]
  exact hR

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
