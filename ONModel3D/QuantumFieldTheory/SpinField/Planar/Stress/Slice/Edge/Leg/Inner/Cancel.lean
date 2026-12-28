module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Fusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Mass
import NonzeroQFT.AngularVolume

/-! # Cancellation of the common fused coefficient on the six diagonals -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

def angular (K : Kernel 2) (Δ : ℝ) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (k : Fin n) (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (t : Spacing) (q : Space n) : ℝ :=
  ∑ j, ∑ s, weight (Insertion.pair b) j s *
    ∑ i, word K Δ t f A k l b j s i (chart k t j s q)

def total (K : Kernel 2) (Δ : ℝ) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (k : Fin n) (t : Spacing) (q : Space n) : ℝ :=
  ∑ l, ∑ b, angular K Δ f A k l b t q

theorem chart_limit (k : Fin n) (j : Fin 3) (s : Bool) (q : Space n) :
    Tendsto (fun t => chart k t j s q) atBot (𝓝 (Fin.cons (q.1 k) q.1)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa only [chart, Fin.cons_zero, zero_smul, add_zero] using
      (tendsto_spacing_zero.smul_const ((frame j s).mulVec q.2)).const_add (q.1 k)
  | succ i =>
    simp only [chart, Fin.cons_succ]
    exact tendsto_const_nhds

theorem angular_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : IsWindow A) (k : Fin n) (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (q : Space n)
    (hy : Function.Injective q.1) (hu : q.2 + base ≠ 0) (hv : q.2 - base ≠ 0) :
    Tendsto (fun t => angular K Δ f A k l b t q) atBot (𝓝 0) := by
  obtain ⟨L,hL⟩ := spin_limit hν hS h k l q hy hu hv
  let w := tests f A k l b
  let W := w (Fin.cons (q.1 k) q.1)
  have hw : Continuous w :=
    (continuous_testWeight hA continuous_const f l b).comp (pin_continuous k)
  have hface (j : Fin 3) (s : Bool) :
      Tendsto (fun t => ∑ i, word K Δ t f A k l b j s i (chart k t j s q))
        atBot (𝓝 (W * L)) := by
    refine ((hw.continuousAt.tendsto.comp (chart_limit k j s q)).mul (hL j s)).congr ?_
    intro t
    simp only [Function.comp_apply, word, term, w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => tendsto_finsetSum Finset.univ
    fun s _ => (hface j s).const_mul (weight (Insertion.pair b) j s))
  simpa only [← Finset.sum_mul, weight_sum, zero_mul, angular] using hsum

theorem ae_total_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : IsWindow A) (k : Fin n) :
    ∀ᵐ q : Space n, Tendsto (fun t => total K Δ f A k t q) atBot (𝓝 0) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_injective_config n),
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (-base)),
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne base)] with q hy hu hv
  have hu' : q.2 + base ≠ 0 := by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hu
  have hsum := tendsto_finsetSum Finset.univ fun l _ => tendsto_finsetSum Finset.univ
    fun b _ => angular_limit hν hS h (f := f) hA k l b q hy hu' (sub_ne_zero.mpr hv)
  simpa only [total, Finset.sum_const_zero] using hsum

theorem total_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : IsWindow A) {U : ℝ} (hb : Support f A R U) (hd : 0 ≤ d) (k : Fin n) :
    Square (window n (R+d) d) (total K Δ f A k) := by
  unfold total angular
  refine Square.sum fun l => Square.sum fun b => Square.sum fun j => Square.sum fun s => ?_
  exact (Square.sum fun i => square_chart hν hS h hA hb hd k l b j s i).mul _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
