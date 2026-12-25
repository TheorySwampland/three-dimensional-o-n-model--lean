module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Potential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Mirror
import Mathlib.Tactic

/-! The reflection inequality for the reading of a box against a window on the other side of
a coordinate plane, steep/capacity.md, support and harmonicity. A window whose potential
vanishes beyond the plane in the units of the radius is not read by the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Tensor (point point_apply mirror mirror_height)
open Chain (potential)
open Duration (Window window)
open Ratio (against continuous_window)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {U : SpinConfiguration N → ℂ} {w : Window}

/-- The reflected square of a window. -/
theorem echo_window (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (w : Window) (n : Normal)
    (k : ℤ) : ∫ σ, (window i j w σ * conj (window i j w (σ ∘ n.mirror k))).re ∂ν.toMeasure =
      w.sum fun y r => r * potential i j ν w (n.mirror k y) := by
  have ha := (Growth.profile h hij).pos 1
  have h1 := Chain.echo_wave h hij true w 1 n k
  have h2 : Chain.echo ν n k (Chain.value i j ν 1 [.wave true w]) =
      (∫ σ, (window i j w σ * conj (window i j w (σ ∘ n.mirror k))).re ∂ν.toMeasure) /
        axial i j ν 1 := by
    rw [Chain.echo, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have h3 (σ : SpinConfiguration N) : Chain.value i j ν 1 [.wave true w] σ =
        window i j w σ / (√(axial i j ν 1) : ℂ) := by
      simp [Chain.value, Chain.Atom.value, Chain.signed, window]
    dsimp only
    rw [h3, h3, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ha.le, Complex.div_ofReal_re]
  rw [h2] at h1
  exact (div_left_inj₀ ha.ne').mp h1

/-- The reflection inequality for a reading and a window on the two sides of a plane. -/
theorem against_sq_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hU : Continuous U)
    {A : Finset Site} (hUl : ∀ σ τ, EqOn σ τ (A : Set Site) → U σ = U τ) {b : Fin 3} {e m : ℤ}
    (he : e = 1 ∨ e = -1) (hA : ∀ x ∈ A, 2 * (e * x b) ≤ m)
    (hw : ∀ x ∈ w.support, m ≤ 2 * (e * x b)) :
    against i j ν U w ^ 2 ≤
      square ν U * w.sum fun y r => r * potential i j ν w (mirror b e m y) := by
  have hr := (Growth.reflected h).1
  have hwl (σ τ : SpinConfiguration N) (hs : EqOn σ τ (w.support : Set Site)) :
      window i j w σ = window i j w τ := Finset.sum_congr rfl fun x hx => by
    dsimp only
    rw [hs hx]
  have h1 := Tensor.schwarz hr he A.finite_toSet (fun x hx => hA x hx) w.support.finite_toSet
    (fun x hx => hw x hx) hU hUl (continuous_window i j w) hwl
  have h2 := echo_window h hij w (.axis b) (e * m)
  have h3 : ∫ σ, (window i j w σ * conj (window i j w (σ ∘ mirror b e m))).re ∂ν.toMeasure =
      w.sum fun y r => r * potential i j ν w (mirror b e m y) := h2
  have h4 : 0 ≤ ∫ σ, (window i j w σ * conj (window i j w (σ ∘ mirror b e m))).re ∂ν.toMeasure := by
    refine QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.complex_nonneg hr (.axis b)
      (k := e * m) w.support.finite_toSet ?_ (continuous_window i j w) hwl
    rcases he with rfl | rfl
    · refine .inr fun x hx => ?_
      have := hw x hx
      simp only [mem_ofPred_eq, Normal.axis_ht]
      omega
    · refine .inl fun x hx => ?_
      have := hw x hx
      simp only [mem_ofPred_eq, Normal.axis_ht]
      omega
  rw [h3] at h1 h4
  exact h1.trans (mul_le_mul_of_nonneg_right (echo_le_square h hU b (e * m)) h4)

/-- Windows on one side of a plane whose potential is negligible on the other side are not
read by the spins there. -/
theorem quiet (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {v : ℕ → Window} {b : Fin 3} {e : ℤ}
    (he : e = 1 ∨ e = -1) {c c' M B : ℝ} (hcc : c' < c)
    (hv : ∀ᶠ R : ℕ in atTop, ((v R).sum fun _ r => |r|) ≤ B ∧ ∀ x ∈ (v R).support,
      ‖point R x‖ ≤ M ∧ c ≤ e * point R x b)
    (hp : ∀ M' η : ℝ, 0 < η → ∀ᶠ R : ℕ in atTop, ∀ z : Site, ‖point R z‖ ≤ M' →
      e * point R z b ≤ (c + c') / 2 → |potential i j ν (v R) z| ≤ η * axial i j ν R)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, ∀ (A : Finset Site) (U : SpinConfiguration N → ℂ),
      Continuous U → (∀ σ τ, EqOn σ τ (A : Set Site) → U σ = U τ) →
        (∀ x ∈ A, e * point R x b ≤ c') →
          against i j ν U (v R) ^ 2 ≤ square ν U * (η * axial i j ν R) := by
  let M' := 2 * (|M| + |c| + |c'| + 1)
  let η' := η / (|B| + 1)
  have hη' : 0 < η' := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (2 / (c - c'))
  filter_upwards [hv, hp M' η' hη', eventually_ge_atTop R₀, eventually_ge_atTop 1]
    with R h1 h2 h3 h4 A U hU hUl hA
  have hr : (1:ℝ) ≤ R := by exact_mod_cast h4
  have hr0 : (0:ℝ) < R := by linarith
  have hgap : 2 ≤ (c - c') * R := by
    have h5 : 2 / (c - c') ≤ (R:ℝ) := hR₀.trans (by exact_mod_cast h3)
    rwa [div_le_iff₀' (sub_pos.mpr hcc)] at h5
  have hg := (Growth.profile h hij).pos R
  have hcoord (x : Site) : (e:ℝ) * point R x b = ((e * x b : ℤ) : ℝ) / R := by
    rw [point_apply]; push_cast; ring
  let m : ℤ := ⌈(c + c') * R⌉
  have hm1 : (c + c') * R ≤ m := Int.le_ceil _
  have hm2 : (m:ℝ) < (c + c') * R + 1 := Int.ceil_lt_add_one _
  have hA' : ∀ x ∈ A, 2 * (e * x b) ≤ m := fun x hx => by
    have h5 := hA x hx
    rw [hcoord, div_le_iff₀ hr0] at h5
    have h6 : (2:ℝ) * ((e * x b : ℤ) : ℝ) ≤ m := by linarith
    exact_mod_cast h6
  have hlow (x : Site) (hx : x ∈ (v R).support) : c * R ≤ ((e * x b : ℤ) : ℝ) := by
    have h5 := (h1.2 x hx).2
    rwa [hcoord, le_div_iff₀ hr0] at h5
  have hw' : ∀ x ∈ (v R).support, m ≤ 2 * (e * x b) := fun x hx => by
    have h5 := hlow x hx
    have h6 : (m:ℝ) ≤ 2 * ((e * x b : ℤ) : ℝ) := by linarith
    exact_mod_cast h6
  refine (against_sq_le h hij hU hUl he hA' hw').trans
    (mul_le_mul_of_nonneg_left ?_ (square_nonneg U))
  have hpot (y : Site) (hy : y ∈ (v R).support) :
      |potential i j ν (v R) (mirror b e m y)| ≤ η' * axial i j ν R := by
    refine h2 _ ?_ ?_
    · have hy1 := (h1.2 y hy).1.trans (le_abs_self M)
      have hy2 (l : Fin 3) : |(y l : ℝ) / R| ≤ |M| := (Tensor.abs_apply_le (point R y) l).trans hy1
      have hpos : 0 ≤ |M| + |c| + |c'| + 1 := by positivity
      refine Tensor.norm_le_of_apply hpos fun l => ?_
      rw [point_apply, Tensor.mirror_apply]
      split_ifs with hl
      · subst hl
        have h5 : ((e * m - y l : ℤ) : ℝ) / R = e * (m / R) - y l / R := by push_cast; ring
        have h6 : |(e:ℝ)| = 1 := by rcases he with rfl | rfl <;> simp
        have h7 : |(m:ℝ) / R| ≤ |c| + |c'| + 1 := by
          rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0, abs_le]
          have h8 := abs_nonneg c
          have h9 := abs_nonneg c'
          constructor
          · nlinarith [neg_abs_le c, neg_abs_le c']
          · nlinarith [le_abs_self c, le_abs_self c']
        rw [h5]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, h6, one_mul]
        linarith [hy2 l]
      · exact (hy2 l).trans (by linarith [abs_nonneg c, abs_nonneg c'])
    · rw [hcoord, mirror_height he, div_le_iff₀ hr0]
      push_cast
      have h5 := hlow y hy
      push_cast at h5
      nlinarith
  have h5 : ∀ y ∈ (v R).support, v R y * potential i j ν (v R) (mirror b e m y) ≤
      |v R y| * (η' * axial i j ν R) := fun y hy => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hpot y hy) (abs_nonneg _)
  refine (Finset.sum_le_sum h5).trans ?_
  rw [← Finset.sum_mul]
  have h6 : ∑ y ∈ (v R).support, |v R y| ≤ |B| + 1 := h1.1.trans (by linarith [le_abs_self B])
  calc _ ≤ (|B| + 1) * (η' * axial i j ν R) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by
      simp only [η']
      field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
