module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cluster.Local

/-! Pass the two-window estimate through weak convergence of finite pin marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
namespace Cluster

open Critical OrderedPhase Filter MeasureTheory QFTInfra.Foundation
open scoped Topology BoundedContinuousFunction

open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : FieldLaw 1}
  {s q : ℕ → ℕ} {n m : ℕ} {L : ℝ} {u : Point 2}

def evaluate (f : Fin n → SpinTest 1) (ω : SpinField.Field 1) : Fin n → ℝ :=
  fun i => ω (f i)

theorem continuous_evaluate (f : Fin n → SpinTest 1) : Continuous (evaluate f) :=
  continuous_pi fun i => continuous_eval_const (f i)

theorem integral_values (h : Limit ν s q P) (f : Fin n → SpinTest 1)
    (F : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ σ, F (values ν (s k) (q k) f σ) ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, F (evaluate f ω) ∂P.toMeasure)) := by
  have he (i : Fin n) : componentTest 0 (projectTest 0 (f i)) = f i := by
    have ht := sum_component_project (f i)
    change ∑ j : Fin 1, componentTest (N := 1) j (projectTest (N := 1) j (f i)) = f i at ht
    rwa [Fin.sum_univ_one] at ht
  have hw : Tendsto (fun k => ν.map (values ν (s k) (q k) f))
      atTop (𝓝 (P.map (evaluate f))) := by
    unfold values evaluate
    simpa only [he] using! h.joint n (fun i => projectTest 0 (f i))
  have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw F
  have hr : (∫ y, F y ∂(P.map (evaluate f)).toMeasure) =
      ∫ ω, F (evaluate f ω) ∂P.toMeasure :=
    integral_map (continuous_evaluate f).aemeasurable F.continuous.aestronglyMeasurable
  rw [hr] at hl
  exact hl.congr fun k =>
    integral_map (continuous_values ν (s k) (q k) f).aemeasurable F.continuous.aestronglyMeasurable

theorem integral_pair (h : Limit ν s q P) (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1)
    (F : (Fin n → ℝ) →ᵇ ℝ) (G : (Fin m → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ σ, F (values ν (s k) (q k) f σ) * G (values ν (s k) (q k) g σ)
        ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, F (evaluate f ω) * G (evaluate g ω) ∂P.toMeasure)) := by
  let p : C((Fin (n + m) → ℝ), Fin n → ℝ) :=
    ⟨fun y i => y (Fin.castAdd m i), continuous_pi fun _ => continuous_apply _⟩
  let r : C((Fin (n + m) → ℝ), Fin m → ℝ) :=
    ⟨fun y i => y (Fin.natAdd n i), continuous_pi fun _ => continuous_apply _⟩
  have ht := integral_values h (Fin.append f g) (F.compContinuous p * G.compContinuous r)
  simpa only [mul_apply, BoundedContinuousFunction.compContinuous_apply,
    p, r, ContinuousMap.coe_mk, values, evaluate, Fin.append_left, Fin.append_right] using! ht

/-- The cluster inequality in the scalar law for all bounded continuous
functions of the indicated finite marginals. -/
theorem bound (h : Limit ν s q P) (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ k, 1 ≤ s k) (hq : Tendsto q atTop atTop)
    (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1)
    (hL : 0 ≤ L) (hf : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ L)
    (hg : ∀ i y, g i y ≠ 0 → ‖y‖ ≤ L) (hu : 8 * (L + 1 + 3) ≤ ‖u‖)
    (F : (Fin n → ℝ) →ᵇ ℝ) (G : (Fin m → ℝ) →ᵇ ℝ) :
    let X := fun ω => F (evaluate f ω)
    let Y := fun ω => G (evaluate (fun j => spatialShift (-u) (g j)) ω)
    |(∫ ω, X ω * Y ω ∂P.toMeasure) -
      (∫ ω, X ω ∂P.toMeasure) * ∫ ω, Y ω ∂P.toMeasure| ≤
      600 * (L + 1 + 3) / ‖u‖ *
        Real.sqrt ((∫ ω, X ω * X ω ∂P.toMeasure) * ∫ ω, Y ω * Y ω ∂P.toMeasure) := by
  let g' := fun j => spatialShift (-u) (g j)
  have hl := ((integral_pair h f g' F G).sub
    ((integral_values h f F).mul (integral_values h g' G))).abs
  have hr := ((integral_pair h f f F F).mul (integral_pair h g' g' G G)).sqrt.const_mul
    (600 * (L + 1 + 3) / ‖u‖)
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hq.eventually (eventually_ge_atTop 1)] with k hk
  simpa only [sq] using! covariance_bound (NonGaussian.Threshold.reflected hν).1 (hs k)
    hk f g hL hf hg hu F.continuous G.continuous

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
