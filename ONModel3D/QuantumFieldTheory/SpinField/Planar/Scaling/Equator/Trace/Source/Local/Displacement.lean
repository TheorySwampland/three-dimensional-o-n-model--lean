module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate

/-! A translated stress stencil costs only the one-step translation
modulus of the entire signed tensor probe, times the number of steps.
No derivative estimate for the sensor is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change (smooth)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation (shift_sub shift_shift shift_zero)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw} {r s l : ℕ} {C D : ℝ}

theorem shift_add (P : Probe) (u v : Site) :
    shift P (u + v) = shift (shift P v) u := by
  apply Prod.ext
  · rfl
  funext i j
  ext σ
  change move (-(u + v)) (P.2 i j) σ = move (-u) (move (-v) (P.2 i j)) σ
  rw [shift_shift, neg_add]

theorem shift_null (P : Probe) : shift P 0 = P := by
  apply Prod.ext
  · rfl
  funext i j
  ext σ
  change move (-0) (P.2 i j) σ = _
  rw [neg_zero, shift_zero]

theorem size_move (hν : IsFreeBoundaryState betaChi ν) {X : Observable}
    (h : Continuous X) (u : Site) : size ν (move u X) = size ν X :=
  congrArg Real.sqrt (Construction.Transfer.invariant ((Threshold.reflected hν).1.stationary u)
    (show Measurable (fun σ => X σ ^ 2) from (h.pow 2).measurable))

theorem cost_shift_sub (hν : IsFreeBoundaryState betaChi ν)
    (C : ℝ) (P : Probe) (u v : Site) :
    cost ν C (shift P (u + v) - shift P u) = C * modulus ν P v := by
  rw [shift_add, cost, Prod.fst_sub]
  change |P.1 - P.1| + C * _ = _
  rw [sub_self, abs_zero, zero_add]
  unfold modulus
  refine congrArg (C * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  let X := (shift P v).2 i j
  let Y := P.2 i j
  have he := size_move hν (X.continuous.sub Y.continuous) (-u)
  rw [shift_sub] at he
  exact he

private theorem scalar_path {g : Site → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (he : ∀ x, ∀ i : Fin 3, |g (x + step i) - g x| ≤ A)
    {u : Site} (hu : u ∈ box l) : |g u - g 0| ≤ 3 * l * A := by
  have aux (v : Site) (hv : v ∈ box l) :
      |g v - g 0| ≤ (Construction.Displacement.steps v : ℝ) * A := by
    induction v using WellFounded.induction (measure Construction.Displacement.steps).wf with
    | h v ih =>
      by_cases h0 : v = 0
      · simp only [h0, sub_self, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) ha
      obtain ⟨w, hw, hstep, i, hi⟩ := Construction.Displacement.before hv h0
      have hwv : Construction.Displacement.steps w < Construction.Displacement.steps v :=
        hstep ▸ Nat.lt_succ_self _
      have hnext : |g v - g w| ≤ A := by
        rcases hi with hi | hi
        · rw [← hi]
          exact he _ _
        · rw [← hi, abs_sub_comm]
          exact he _ _
      rw [← hstep, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add hnext (ih w hwv hw))
  exact (aux _ hu).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Construction.Displacement.steps_le hu) ha)

theorem displacement (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (P : Probe) {K : ℝ}
    (hk : ∀ i, modulus ν P (step i) ≤ K) {u : Site} (hu : u ∈ box l) :
    |evaluate hU (shift P u) - evaluate hU P| ≤ 3 * l * (C * K) := by
  have hC := (Real.sqrt_nonneg _).trans (hU.state 0 0).2
  have hK : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (hk 0)
  have he (x : Site) (i : Fin 3) :
      |evaluate hU (shift P (x + step i)) - evaluate hU (shift P x)| ≤ C * K := by
    rw [← map_sub]
    exact (bound hU _).trans ((cost_shift_sub hν C P _ _).trans_le
      (mul_le_mul_of_nonneg_left (hk i) hC))
  simpa only [shift_null] using scalar_path (g := fun v => evaluate hU (shift P v))
    (mul_nonneg hC hK) he hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe
end
