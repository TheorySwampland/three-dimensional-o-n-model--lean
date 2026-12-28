module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center

/-!
# From sup bounds to first moments

A decay rate of centered predictions in terms of the sup norm is iterated over
truncations. The result is the same rate in terms of the first moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment

open Critical NonGaussian Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {χ : (Fin 2 → Bool) → ℝ}
    {X Y : Observable} {r s k b : ℕ} {p A C M U W : ℝ}

theorem prediction_le_sup (hX : IsBoundedObservable X) (hW : ∀ ω, |X ω| ≤ W) (s : ℕ) :
    prediction X s ≤ W := by
  rw [prediction_wall hX.1]
  have hb (ω) : |gibbsAverage (box (s-1)) X ω| ≤ W := by
    simpa only [gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := X)
        (μ := (updateLaw betaChi (box (s-1)) ω).toMeasure)
        (C := W) (Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (hW τ))
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono ((hX.gibbsAverage _).integrable (freeCube s)).abs (integrable_const W) hb

theorem bounded_centered (hX : IsBoundedObservable X) : IsBoundedObservable (centered ν X) :=
  hX.sub (.of_continuous continuous_const)

/-- The class of bounded readings of one character supported in a box. -/
structure Probe (χ : (Fin 2 → Bool) → ℝ) (r : ℕ) (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  local_ : DependsOn X (box r : Set Site)
  colored : Colored χ X

/-- Decay of the centered prediction in terms of the sup norm. -/
def SupGain (ν : ProbabilityMeasure (SpinConfiguration 2)) (χ : (Fin 2 → Bool) → ℝ)
    (p U : ℝ) (k R : ℕ) : Prop :=
  ∀ r : ℕ, R ≤ r → ∀ X, Probe χ r X → ∀ W : ℝ, (∀ ω, |X ω| ≤ W) → ∀ s : ℕ, k*r ≤ s →
    prediction (centered ν X) s ≤ U * ((r:ℝ)/s)^p * W

theorem centered_base (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ X, IsBoundedObservable X →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, r ≤ s →
        prediction (centered ν X) s ≤ A * prediction X r := by
  obtain ⟨D, hD, hd⟩ := predictionComparison ht
  obtain ⟨E, hE, he⟩ := Gap.Compact.productControl hν ht
  obtain ⟨R, hR⟩ := eventually_atTop.mp hd
  refine ⟨D + E, by positivity, max R 2, fun r hr X hX hs s hrs => ?_⟩
  have h₁ := hR r (le_of_max_le_left hr) X hX hs s hrs
  have h₂ : |∫ σ, X σ ∂ν.toMeasure| ≤ E * prediction X r :=
    Stress.Fixed.Gap.Infinity.mean_price he (le_of_max_le_right hr) hX hs
  let c : Observable := fun _ => -∫ σ, X σ ∂ν.toMeasure
  have hc : IsBoundedObservable c := .of_continuous continuous_const
  have h₃ : prediction c s ≤ |∫ σ, X σ ∂ν.toMeasure| :=
    prediction_le_sup hc (fun _ => (abs_neg _).le) s
  have he' : centered ν X = X + c := funext fun σ => sub_eq_add_neg _ _
  rw [he', add_mul]
  exact (prediction_add_le hX hc s).trans (add_le_add h₁ (h₃.trans h₂))

private theorem base_le (hp : 0 < p) (hA : 0 < A) (hc : A * ((k : ℝ)*b)^p ≤ C)
    (hs : 0 < s) (hr : s < k*(b*r)) : A ≤ C * ((r : ℝ)/s)^p := by
  have h : 1 ≤ ((k : ℝ)*b*((r : ℝ)/s))^p := by
    refine Real.one_le_rpow ?_ hp.le
    rw [← mul_div_assoc, one_le_div (Nat.cast_pos.mpr hs), mul_assoc]
    exact_mod_cast hr.le
  have he := le_mul_of_one_le_right hA.le h
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc (by positivity))

private theorem step_le (hb : 0 < b) (hc : 2*U*M*(b:ℝ)^p ≤ C) {m : ℝ} (hm : 0 ≤ m) :
    U * (((b*r:ℕ):ℝ)/s)^p * (M*m) +
      C * (((b*r:ℕ):ℝ)/s)^p * ((2*(b:ℝ)^p)⁻¹*m) ≤ C * ((r:ℝ)/s)^p * m := by
  have hb' : 0 < (b:ℝ)^p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hb) _
  rw [Nat.cast_mul, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((r:ℝ)/s)^p*m by positivity)
  have h2 : (b:ℝ)^p * (2*(b:ℝ)^p)⁻¹ = 1/2 := by field_simp
  linarith only [he, congrArg (fun x => C * ((r:ℝ)/s)^p * m * x) h2]

theorem Probe.sub (hX : Probe χ r X) (hY : Probe χ s Y) (h : r ≤ s) : Probe χ s (X - Y) where
  bounded := hX.bounded.sub hY.bounded
  local_ := fun _ _ he => congrArg₂ (· - ·)
    (hX.local_ fun x hx => he x (Critical.Cut.box_subset h hx)) (hY.local_ he)
  colored := hX.colored.sub hY.colored

/-- The rate of the sup norm holds for the first moment, at every larger radius. -/
theorem SupGain.first {σ K E : ℝ} {R : ℕ} (h : SupGain ν χ p U k R)
    (hχ : ∀ e, χ e = 1 ∨ χ e = -1) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hw : Thin.PowerOne σ E K) (hσ : 0 < σ)
    (hp : 0 < p) (hp' : p < 2*σ) (hU : 0 < U) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ X, Probe χ r X → ∀ s : ℕ, r ≤ s →
      prediction (centered ν X) s ≤ C * ((r:ℝ)/s)^p * prediction X r := by
  obtain ⟨b, hb, M, hM, hstep⟩ := colored_step ht hw hσ hp'
  obtain ⟨A, hA, N, hbase⟩ := centered_base hν ht
  let C := max (A * ((k : ℝ)*b)^p) (2*U*M*(b:ℝ)^p)
  have hC : 0 < C := (show 0 < 2*U*M*(b:ℝ)^p by positivity).trans_le (le_max_right _ _)
  refine ⟨C, hC, max (max N R) 1, ?_⟩
  suffices H : ∀ d s r : ℕ, s - r = d → max (max N R) 1 ≤ r → ∀ X, Probe χ r X → r ≤ s →
      prediction (centered ν X) s ≤ C * ((r:ℝ)/s)^p * prediction X r from
    fun r hr X hX s hs => H _ s r rfl hr X hX hs
  intro d s
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro r hd hr X hX hs
  have hr₁ : 0 < r := (le_of_max_le_right hr)
  have hr₂ : N ≤ r := le_of_max_le_left (le_of_max_le_left hr)
  have hr₃ : R ≤ r := le_of_max_le_right (le_of_max_le_left hr)
  have hbr : r < b*r := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) hr₁
  by_cases hs' : s < k*(b*r)
  · exact (hbase r hr₂ X hX.bounded hX.local_ s hs).trans (mul_le_mul_of_nonneg_right
      (base_le hp hA (le_max_left _ _) (by omega) hs') (prediction_nonneg X r))
  · have hs₁ : k*(b*r) ≤ s := not_lt.mp hs'
    have hs₂ : b*r ≤ s := (Nat.le_mul_of_pos_left _ hk).trans hs₁
    obtain ⟨Y, hY, hD, hc, hW, hres⟩ := hstep χ hχ r hr₁ X hX.bounded hX.local_ hX.colored
    have hY' : Probe χ (b*r) Y := ⟨hY, hD, hc⟩
    have hz := ih (s-b*r) (by omega) (b*r) rfl (hr.trans hbr.le) _ (hX.sub hY' hbr.le) hs₂
    have hy := h (b*r) (hr₃.trans hbr.le) Y hY' _ hW s hs₁
    have he : centered ν X = centered ν Y + centered ν (X - Y) := by
      funext σ
      have hi : (∫ τ, (X - Y) τ ∂ν.toMeasure) = (∫ τ, X τ ∂ν.toMeasure) - ∫ τ, Y τ ∂ν.toMeasure :=
        integral_sub (hX.bounded.integrable ν) (hY.integrable ν)
      change _ = Y σ - _ + ((X - Y) σ - ∫ τ, (X - Y) τ ∂ν.toMeasure)
      rw [hi, Pi.sub_apply, centered]
      ring
    rw [he]
    refine (prediction_add_le (bounded_centered hY)
      (bounded_centered (hX.bounded.sub hY)) s).trans ?_
    exact (add_le_add hy (hz.trans (mul_le_mul_of_nonneg_left hres (by positivity)))).trans
      (step_le (by omega) (le_max_right _ _) (prediction_nonneg X r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment
end
