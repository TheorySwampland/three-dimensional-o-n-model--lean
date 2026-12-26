module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Potential

/-! A magnetic window with a negligible Newton potential beyond a coordinate plane.
The scalar estimates of `Chain.wave_quiet` apply to each fixed direction in the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f : Fin N → ℝ}

theorem Context.wave_quiet (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    {v : ℕ → Site →₀ ℝ} {a b : Fin 3} (hab : a ≠ b) {c d δ D B : ℝ} (hδ : 0 < δ)
    (hv : ∀ᶠ R : ℕ in atTop, ((v R).sum fun _ r => |r|) ≤ B ∧ ∀ x ∈ (v R).support,
      ‖x‖ ≤ D * R ∧ |x a - c * R| ≤ δ * R ∧ (x b : ℝ) ≤ d * R)
    (hp : ∀ Λ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ z : Site, ‖z‖ ≤ Λ * R →
      (d + δ) * R ≤ z b → |potential i j ν (v R) z| ≤ ε * axial i j ν R)
    (n : ℕ) {κ Λ η : ℝ} (hκ : 0 < κ) (hκδ : κ ≤ δ) (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ W : List (Label N), W.length ≤ n → Table i κ Λ R W →
      (∀ d ∈ W, 2 * δ * R ≤ |d.site a - c * R|) → |probe i j ν R f W (v R)| ≤ η := by
  let L := |D| + |Λ| + |c| + |d| + δ + 1
  obtain ⟨ζ,hζ,h1⟩ := H.slab (n + 1) hκ hκδ (show 0 ≤ L by positivity)
    (le_max_left 1 B) hη
  filter_upwards [hv,hp (5 * L) (ζ / (2 * (|B| + 1))) (by positivity),h1,
    eventually_ge_atTop 1] with R hv hp hR hR1 W hn hS hW
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0:ℝ) ≤ R := by linarith
  have hDL : D ≤ L := by
    simp only [L]
    linarith [le_abs_self D,abs_nonneg Λ,abs_nonneg c,abs_nonneg d]
  have hΛL : Λ ≤ L := by
    simp only [L]
    linarith [le_abs_self Λ,abs_nonneg D,abs_nonneg c,abs_nonneg d]
  let k : ℤ := ⌈(2 * d + δ) * R⌉
  have hk1 : (2 * d + δ) * R ≤ k := Int.le_ceil _
  have hk2 : (k:ℝ) < (2 * d + δ) * R + 1 := Int.ceil_lt_add_one _
  have hk : |(k:ℝ)| ≤ 2 * L * R := by
    have h2 : |(2 * d + δ) * R| ≤ (2 * |d| + δ) * R := by
      rw [abs_mul,Nat.abs_cast]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_two,abs_of_pos hδ]
    have h3 : (2 * |d| + δ) * R + 1 ≤ 2 * L * R := by
      have h4 : 0 ≤ (|D| + |Λ| + |c|) * R := by positivity
      have h5 : 0 ≤ δ * R := by positivity
      simp only [L]
      nlinarith
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1,h2.2]
  have hs (x) (hx : x ∈ (v R).support) : ‖x‖ ≤ L * R :=
    (hv.2 x hx).1.trans (mul_le_mul_of_nonneg_right hDL hR0)
  rw [probe_integral]
  refine hR (v R).support _ W a b c k hab ?_
    (fun x hx => ⟨hs x hx,(hv.2 x hx).2.1⟩)
    (wave_expression i j ν R hf (hv.1.trans (le_max_right 1 B)) hs (Nat.le_add_left _ _) κ)
    (hn.trans (Nat.le_succ n)) (hS.mono le_rfl hΛL) hW hk ?_ ?_
  · simp only [L]
    linarith [abs_nonneg D,abs_nonneg Λ,abs_nonneg d]
  · intro x hx
    have h3 := (hv.2 x hx).2.2
    have h4 : 0 ≤ δ * R := by positivity
    have h5 : (2:ℝ) * x b ≤ k := by linarith
    exact_mod_cast h5
  · refine wave_echo_le H.state H.ne hf _ _ _ hζ hv.1 fun y hy => hp _ ?_ ?_
    · refine (norm_mirror_le _ k y).trans ?_
      linarith [hs y hy]
    · have h4 := (hv.2 y hy).2.2
      rw [Normal.axis_mirror]
      simp only [QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
      push_cast
      linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
