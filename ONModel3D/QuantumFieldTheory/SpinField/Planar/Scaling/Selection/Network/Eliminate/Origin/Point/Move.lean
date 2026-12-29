module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moving an axial-unit spin by a distance vanishing in physical
units has vanishing free prediction at each positive shell radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics Stress
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror detects)
open Equator.Rigid (axialUnit axialUnit_kernel Growth)
open Recovery (location)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))

private theorem fraction (ha : Vanishing a) {t : ℝ} (ht : 0 < t)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R)) :
    Tendsto (fun i => (a i).val * (⌊t * (r i : ℝ)⌋₊ : ℝ)) atTop (𝓝 (t * R)) := by
  have h := hr.const_mul t
  have h' := h.sub ha
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h' h (fun i => ?_) fun i => ?_
  · have hi := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (t * (r i : ℝ))) (a i).property
    rw [mul_add, mul_one] at hi
    change t * ((a i).val * (r i : ℝ)) - (a i).val ≤ _
    rw [mul_left_comm t]
    linarith only [hi]
  · calc
      _ ≤ (a i).val * (t * (r i : ℝ)) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg ht.le (Nat.cast_nonneg (r i))))
          (a i).property.le
      _ = _ := mul_left_comm _ _ _

include hν hS hp hQ ha hl in
private theorem shifted_bound (hR : 0 < R)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    {u : ℕ → Site} (hu : Tendsto (fun i => location (a i) (u i)) atTop (𝓝 0))
    (c : Fin 2) :
    ∃ C : ℝ, ∀ᶠ i in atTop,
      prediction (fun σ => (axialUnit hν (a i)).val * (σ (u i)).val c) (r i) ≤ C := by
  let d (i : ℕ) := Thermal.Reheat.distance (a i) (R / 8)
  have hR' : 0 < R / 8 := by positivity
  have hd := Thermal.Reheat.distance_limit ha hR'
  obtain ⟨B, hB, hb⟩ := Sample.leg hν hS hp hQ hR'
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner Current.bounded_twist
  have hg := ((hu.norm.add (hd.const_mul (4 : ℝ))).add ha).eventually_lt hr (by
    simp only [norm_zero, zero_add, add_zero]
    linarith only [hR])
  refine ⟨C * B, ?_⟩
  filter_upwards [hg, (Thermal.Reheat.distance_top ha hR').eventually_ge_atTop 2,
    hb ha hl hd, (tendsto_radius_steps ha hR hr).eventually_ge_atTop 1] with i hi hdi hbi hri
  let X : Observable := fun σ => (axialUnit hν (a i)).val * (σ 0).val c
  have hX : IsBoundedObservable X := (coordinate_bounded 0 c).smul _
  have hx : DependsOn X (box (d i) : Set Site) := by
    intro σ τ hστ
    have h0 : (0 : Site) ∈ (box (d i) : Set Site) := mem_box_norm.mpr (by simp)
    simp only [X, hστ 0 h0]
  have hfit : StatisticalMechanics.move (u i) (box (4 * d i)) ⊆ box (r i - 1) := by
    intro x hxi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hxi
    have hnorm : ‖location (a i) (u i)‖ = (a i).val * ‖u i‖ := norm_sample_site _ _
    rw [hnorm] at hi
    have hle : ‖u i‖ + 4 * (d i : ℝ) + 1 ≤ (r i : ℝ) := by
      apply le_of_mul_le_mul_left _ (a i).property
      convert hi.le using 1
      ring
    change u i + v ∈ box (r i - 1)
    apply mem_box_norm.mpr
    rw [Nat.cast_sub hri, Nat.cast_one]
    have hv' := mem_box_norm.mp hv
    push_cast at hv'
    exact (norm_add_le _ _).trans (by linarith only [hv', hle])
  have he := Gap.Infinity.product_price (x := fun _ : Fin 1 => u i)
    (q := fun _ => d i) (X := fun _ => X)
    (fun j k hjk => (hjk (Subsingleton.elim j k)).elim)
    (fun _ => lt_of_lt_of_le (by decide : 0 < 2) hdi)
    (by omega : 0 < r i) (fun _ => hfit) hC (fun _ => hc _ hdi)
    (fun _ => hX) (fun _ => hx)
  have hword : boxWord (fun _ : Fin 1 => u i) (fun _ => X) =
      fun σ => (axialUnit hν (a i)).val * (σ (u i)).val c := by
    funext σ
    rw [boxWord, Fin.prod_univ_one]
    change (axialUnit hν (a i)).val * (σ (u i + 0)).val c = _
    rw [add_zero]
  rw [hword, pow_one, Fin.prod_univ_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hbi c) hC.le)

private theorem reflected_limit {u : ℕ → Site} {n : ℕ → ℕ} {d : ℝ}
    (hu : Tendsto (fun i => location (a i) (u i)) atTop (𝓝 0))
    (hn : Tendsto (fun i => (a i).val * (n i : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun i => position (a i) (axisReflection 2 (2 * (n i : ℤ)) (u i)))
      atTop (𝓝 (Pi.single (2 : Fin 3) (2 * d) : Point 2)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hj := tendsto_pi_nhds.mp hu j
  by_cases he : j = 2
  · subst j
    have h := (hn.const_mul (2 : ℝ)).sub hj
    simp only [Pi.zero_apply, sub_zero] at h
    rw [Pi.single_eq_same]
    refine h.congr fun i => ?_
    simp only [axisReflection, Function.update_self, position, location,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  · simpa only [axisReflection, position, Function.update_of_ne he, Pi.single_eq_of_ne he,
      Pi.zero_apply, location] using hj

include hν hS hp ha hl in
private theorem pair_limit {x y : Point 2} {u v : ℕ → Site}
    (hunit : 0 < Equator.Rigid.line Q 1) (hne : x ≠ y)
    (hu : Tendsto (fun i => position (a i) (u i)) atTop (𝓝 x))
    (hv : Tendsto (fun i => position (a i) (v i)) atTop (𝓝 y)) (c : Fin 2) :
    Tendsto (fun i => (axialUnit hν (a i)).val ^ 2 *
      ∫ σ, (σ (u i)).val c * (σ (v i)).val c ∂ν.toMeasure)
      atTop (𝓝 (Equator.Rigid.normalizedKernel Q 2 (fun _ => c) ![x, y])) := by
  have h : Tendsto (fun i => position (a i) ∘ ![u i, v i]) atTop (𝓝 ![x, y]) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact hu
    · exact hv
  simpa only [spinMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    axialUnit_kernel hν hS hp ha hl hunit (fun _ => c) (Matrix.injective_pair_iff_ne.mpr hne) h

include hν hS hp hQ ha hl in
private theorem mirror_limit {n : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hn : Tendsto (fun i => (a i).val * (n i : ℝ)) atTop (𝓝 d))
    {u v : ℕ → Site} (hu : Tendsto (fun i => location (a i) (u i)) atTop (𝓝 0))
    (hv : Tendsto (fun i => location (a i) (v i)) atTop (𝓝 0)) (c : Fin 2) :
    Tendsto (fun i => mirror ν
      (fun σ => (axialUnit hν (a i)).val * ((σ (u i)).val c - (σ (v i)).val c)) (n i))
      atTop (𝓝 0) := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hunit := hg.unit hν hS hp hQ
  let b : Point 2 := Pi.single 2 (2 * d)
  have hne : (0 : Point 2) ≠ b := by
    intro he
    have he' := congrFun he (2 : Fin 3)
    simp only [b, Pi.zero_apply, Pi.single_eq_same] at he'
    linarith
  let w (i : ℕ) (x : Site) := axisReflection 2 (2 * (n i : ℤ)) x
  have hU := reflected_limit hu hn
  have hV := reflected_limit hv hn
  have h₁ := pair_limit hν hS hp ha hl hunit hne hu hU c
  have h₂ := pair_limit hν hS hp ha hl hunit hne hu hV c
  have h₃ := pair_limit hν hS hp ha hl hunit hne hv hU c
  have h₄ := pair_limit hν hS hp ha hl hunit hne hv hV c
  have h := (h₁.sub h₂).sub (h₃.sub h₄)
  simp only [sub_self] at h
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun i => ?_
  rw [mirror]
  apply congrArg Real.sqrt
  let A (x y : Site) (σ : SpinConfiguration 2) : ℝ := (σ x).val c * (σ y).val c
  have hA (x y : Site) : Integrable (A x y) ν.toMeasure :=
    ((coordinate_bounded x c).mul (coordinate_bounded y c)).integrable ν
  have he : (fun σ =>
      (axialUnit hν (a i)).val * ((σ (u i)).val c - (σ (v i)).val c) *
      ((axialUnit hν (a i)).val * ((σ (w i (u i))).val c - (σ (w i (v i))).val c))) =
      fun σ => (axialUnit hν (a i)).val ^ 2 *
        ((A (u i) (w i (u i)) σ - A (u i) (w i (v i)) σ) -
          (A (v i) (w i (u i)) σ - A (v i) (w i (v i)) σ)) := by
    funext σ
    dsimp only [A]
    ring
  change _ = ∫ σ,
    (axialUnit hν (a i)).val * ((σ (u i)).val c - (σ (v i)).val c) *
      ((axialUnit hν (a i)).val * ((σ (w i (u i))).val c - (σ (w i (v i))).val c))
      ∂ν.toMeasure
  rw [he, integral_const_mul]
  have hsub (x y z t : Site) :
      (∫ σ, A x y σ - A z t σ ∂ν.toMeasure) =
        (∫ σ, A x y σ ∂ν.toMeasure) - ∫ σ, A z t σ ∂ν.toMeasure :=
    integral_sub (hA x y) (hA z t)
  have hdif :
      (∫ σ, (A (u i) (w i (u i)) σ - A (u i) (w i (v i)) σ) -
        (A (v i) (w i (u i)) σ - A (v i) (w i (v i)) σ) ∂ν.toMeasure) =
      (∫ σ, A (u i) (w i (u i)) σ - A (u i) (w i (v i)) σ ∂ν.toMeasure) -
      ∫ σ, A (v i) (w i (u i)) σ - A (v i) (w i (v i)) σ ∂ν.toMeasure :=
    integral_sub ((hA _ _).sub (hA _ _)) ((hA _ _).sub (hA _ _))
  rw [hdif, hsub, hsub]
  dsimp only [A, w]
  ring

include hν hS hp hQ ha hl in
/-- The free prediction does not resolve the difference of two
axially normalized spins approaching the same central point. -/
theorem move (hR : 0 < R)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    {u v : ℕ → Site} (hu : Tendsto (fun i => location (a i) (u i)) atTop (𝓝 0))
    (hv : Tendsto (fun i => location (a i) (v i)) atTop (𝓝 0)) (c : Fin 2) :
    Tendsto (fun i => prediction
      (fun σ => (axialUnit hν (a i)).val * ((σ (u i)).val c - (σ (v i)).val c)) (r i))
      atTop (𝓝 0) := by
  let X (i : ℕ) : Observable := fun σ =>
    (axialUnit hν (a i)).val * ((σ (u i)).val c - (σ (v i)).val c)
  let b (i : ℕ) : ℕ := ⌈‖u i‖ + ‖v i‖⌉₊
  have hsm : Tendsto (fun j => (a j).val * (b j : ℝ)) atTop (𝓝 0) := by
    have hh := (hu.norm.add hv.norm).add ha
    simp only [norm_zero, add_zero] at hh
    refine squeeze_zero (fun j => mul_nonneg (a j).property.le (Nat.cast_nonneg _)) (fun j => ?_) hh
    have hu' : ‖location (a j) (u j)‖ = (a j).val * ‖u j‖ := norm_sample_site _ _
    have hv' : ‖location (a j) (v j)‖ = (a j).val * ‖v j‖ := norm_sample_site _ _
    rw [hu', hv']
    calc
      _ ≤ (a j).val * (‖u j‖ + ‖v j‖ + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (a j).property.le
      _ = _ := by simp only [mul_add, mul_one]
  have hb (i : ℕ) : IsBoundedObservable (X i) :=
    ((coordinate_bounded (u i) c).sub (coordinate_bounded (v i) c)).smul _
  refine detects hν Current.bounded_twist r b X (tendsto_radius_steps ha hR hr) hb ?_ ?_ ?_ ?_
  · intro i σ τ he
    have hu' : u i ∈ (box (b i) : Set Site) := mem_box_norm.mpr
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (Nat.le_ceil _))
    have hv' : v i ∈ (box (b i) : Set Site) := mem_box_norm.mpr
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (Nat.le_ceil _))
    simp only [X, he _ hu', he _ hv']
  · intro k
    have ht := hsm.const_mul (k : ℝ)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_lt hr hR] with i hi
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact ((mul_lt_mul_iff_right₀ (a i).property).mp
      (by simpa only [mul_left_comm (a i).val (k : ℝ)] using hi)).le
  · intro t ht _
    have hd := fraction ha ht hr
    have htr : 0 < t * R := mul_pos ht hR
    obtain ⟨C₁, h₁⟩ := shifted_bound hν hS hp hQ ha hl htr hd hu c
    obtain ⟨C₂, h₂⟩ := shifted_bound hν hS hp hQ ha hl htr hd hv c
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with i hi hj
    let U : Observable := fun σ => (axialUnit hν (a i)).val * (σ (u i)).val c
    let V : Observable := fun σ => (axialUnit hν (a i)).val * (σ (v i)).val c
    have hU : IsBoundedObservable U := (coordinate_bounded (u i) c).smul _
    have hV : IsBoundedObservable V := (coordinate_bounded (v i) c).smul _
    have he : X i = U + (-1 : ℝ) • V := by
      ext σ
      simp only [X, U, V, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
      ring
    rw [he]
    refine (prediction_add_le hU (hV.smul (-1)) _).trans ?_
    rw [prediction_smul, abs_neg, abs_one, one_mul]
    exact add_le_add hi hj
  · intro t ht _
    exact mirror_limit hν hS hp hQ ha hl (mul_pos ht hR) (fraction ha ht hr) hu hv c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point
end
