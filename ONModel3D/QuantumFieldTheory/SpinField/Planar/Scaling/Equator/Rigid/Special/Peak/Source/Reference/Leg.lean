module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Term
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Track the moving separation in the exact logarithmic
calibration. Its denominator has a strictly positive limit, and
the quotient is read by a three-point word off both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Mixed (Symbol Table)
open Cloud (time to_integer)
open Stress.Fixed.Construction.Response (mesh)
open Peak.Wall (terminal)
open Equator.Quiet.Profile (amp amp_pos level width bump)
open Frame (traceWord)
open Selection.Observation.Estimate.Single (spin)

variable {F : ℕ → Frame} {a : ℕ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {u : Ultrafilter ℕ} {v : ℕ → ℝ} {s b h R : ℝ}

theorem leg_limit (ht : Tendsto (time F) u atTop) (s : ℝ) (hv : Tendsto v u (𝓝 b)) :
    Tendsto (fun i => (F i).position ((F i).tracePoint s (v i))) u (𝓝 (leg s b)) := by
  have ha := (hv.const_sub s).rexp
  have he := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hc : Tendsto (fun i => (width (time F i + s - v i) : ℝ) / exp (time F i)) u
      (𝓝 (exp (s-b))) := by
    have hh := ha.add he
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hh ?_ ?_
    · filter_upwards with i
      rw [le_div_iff₀ (exp_pos _), mul_comm, ← exp_add, ← add_sub_assoc]
      exact Nat.le_ceil _
    filter_upwards with i
    change _ ≤ exp (s-v i) + exp (-(time F i))
    rw [div_le_iff₀ (exp_pos _), add_mul, exp_neg, inv_mul_cancel₀ (exp_pos _).ne',
      mul_comm, ← exp_add, ← add_sub_assoc]
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = 0
  · subst j
    simpa only [Frame.tracePoint, Frame.position, Equator.Quiet.Profile.Count.dilation,
      Pi.single_eq_same, Int.cast_natCast, leg, time] using hc
  simp [Frame.position, Frame.tracePoint, Equator.Quiet.Profile.Count.dilation,
    Pi.single_eq_of_ne hj, leg]

theorem mesh_zero (ht : Tendsto (time F) u atTop) :
    Tendsto (fun i => Stress.position (mesh (terminal (time F i))) 0) u (𝓝 (0 : Point 2)) :=
  to_integer ht (w := fun _ => 0) (by simp [Frame.position_zero])

variable (A : Table u ν (time F) (reading F a)) (hF : ∀ i, (F i).ν = ν)
    (ht : Tendsto (time F) u atTop)

def denominator {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (s b : ℝ) := A.H _ two ![0,leg s b]
def kernel {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (s b : ℝ) (x : Point 2) := A.H _ three ![0,leg s b,x] / denominator A s b

include hF ht

theorem pair_limit (s : ℝ) (hv : Tendsto v u (𝓝 b)) :
    Tendsto (fun i => pair (F i) ((F i).tracePoint s (v i))) u (𝓝 (denominator A s b)) := by
  have ha : Function.Injective (![0,leg s b] : Config 2 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [leg_ne, Ne.symm (leg_ne s b)] at hij ⊢
  have hp := to_integer ht (w := fun i => (F i).tracePoint s (v i)) (leg_limit ht s hv)
  refine ((A.read two).moving (x := fun i => ![0,(F i).tracePoint s (v i)]) ha
    (tendsto_pi_nhds.mpr ?_)).congr ?_
  · intro i
    fin_cases i
    · exact mesh_zero ht
    exact hp
  intro i
  have hh := pair_eq (F i) (a i) ((F i).tracePoint s (v i))
  rw [hF] at hh
  exact hh

theorem denominator_pos (hν : IsFreeBoundaryState betaChi ν) (s : ℝ) (hb : |b| ≤ 1) :
    0 < denominator A s b := by
  obtain ⟨K, hp, hk⟩ := pair_lower hν s
  exact hp.trans_le (ge_of_tendsto (pair_limit A hF ht s (v := fun _ => b)
    tendsto_const_nhds) (.of_forall fun i => hk _ (hF i) _ hb))

theorem term_limit (hν : IsFreeBoundaryState betaChi ν) (s : ℝ) (hb : |b| ≤ 1)
    (hv : Tendsto v u (𝓝 b)) {z : ℕ → Site} {x : Point 2}
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 x))
    (hx : x ≠ 0) (hy : x ≠ leg s b) :
    Tendsto (fun i => (F i).traceTerm ((F i).tracePoint s (v i)) (z i) / a i) u
      (𝓝 (kernel A s b x)) := by
  have ha : Function.Injective (![0,leg s b,x] : Config 2 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [leg_ne, Ne.symm (leg_ne s b), hx, Ne.symm hx, hy, Ne.symm hy] at hij ⊢
  have hp := to_integer ht (w := fun i => (F i).tracePoint s (v i)) (leg_limit ht s hv)
  simp_rw [ratio_eq]
  refine Tendsto.div ?_ (pair_limit A hF ht s hv) (denominator_pos A hF ht hν s hb).ne'
  refine ((A.read three).moving (x := fun i => ![0,(F i).tracePoint s (v i),z i]) ha
    (tendsto_pi_nhds.mpr ?_)).congr ?_
  · intro i
    fin_cases i
    · exact mesh_zero ht
    · exact hp
    exact to_integer ht hz
  intro i
  have hh := triple_eq (F i) (a i) ((F i).tracePoint s (v i)) (z i)
  rw [hF] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
