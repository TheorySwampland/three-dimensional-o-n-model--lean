module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Supremum
import Mathlib.Tactic.Positivity

/-! A weighted table can be realized directly from the scalar
observations. No closure of the original labels under integration
against arbitrary continuous functionals is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open PowerSeries BoundedContinuousFunction Selection.Terminal Selection.Letter
open UniqueCFT.Rigidity.Arc (complexSeries scalar)

variable {Ω α β ι : Type} [TopologicalSpace Ω] [DiscreteTopology Ω] [Fintype ι]
    {T : Observation ι α} {z : Ω → α} {c : Ω → ℝ}
    {R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ)}

def sample (ω : Ω) : Functional Ω := evalCLM ℂ ω

omit [DiscreteTopology Ω] in
theorem sample_bound (ω : Ω) : ‖sample ω‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact f.norm_coe_le_norm ω

omit [DiscreteTopology Ω] in
theorem Bounded.sample_lift (h : Bounded T z c) (hr : ReadsBounded c R)
    (a : Arc ι) (ω : Ω) :
    (combine T z (integrate R)).lift a (sample ω,[]) = PowerSeries.C (c ω:ℂ) * T.lift a (z ω) := by
  let U := combine T z (integrate R)
  let B : Observation ι (List ι) :=
    { seed := fun v => (c ω:ℂ) * T.seed (move T z v ω)
      shift := fun v i => v ++ [i]
      row := fun _ => [] }
  have hu : B.Controlled a (fun v => U.lift a (sample ω,v)) := by
    constructor
    · intro v
      rw [(U.controlled a).1]
      obtain ⟨K,hK,hb⟩ := h []
      have he := hr (fun u => T.seed (move T z v u))
        (K^(v.length+1) * v.length.factorial) (by positivity) (hb v)
      exact he.2 ω
    intro v
    exact (U.controlled a).2 (sample ω,v)
  have ht : B.Controlled a (fun v => PowerSeries.C (c ω:ℂ) * T.lift a (move T z v ω)) := by
    constructor
    · intro v
      rw [map_mul,constantCoeff_C,(T.controlled a).1]
    intro v
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero,
      (T.controlled a).2,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    simp only [B,move,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrFun (hu.unique ht) []

variable [DecidableEq ι] {O : Observation ι β} {F : ι → MvPowerSeries ι ℝ}
    {P : Ω → MvPowerSeries ι ℝ}

theorem Bounded.emit (h : Bounded T z c)
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) T)
    (hO : Period.Discrete F O) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hg : Branch.Growth O)
    (hp : ∀ ω, Agrees (fun i => complexSeries ι (F i)) T (z ω) (complexSeries ι (P ω))) :
    ∃ Z : (ι → ℝ) → Ω →ᵇ ℝ, AnalyticAt ℝ Z 0 ∧
      ∀ ω, complexSeries ι (MvPowerSeries.C (c ω) * P ω) - scalar (fun x => Z x ω) ∈
        forceIdeal (fun i => complexSeries ι (F i)) := by
  obtain ⟨R,hr⟩ := retraction c
  refine (combine_continuous z (integrate R) (integrate_continuous R)).period
    (combine_jets z (integrate R) hj) hO hz hd hg (h.growth hr)
    sample_bound (P := fun ω => MvPowerSeries.C (c ω) * P ω) ?_
  intro ω a ha n hf
  have he : a (complexSeries ι (MvPowerSeries.C (c ω))) = PowerSeries.C (c ω:ℂ) := by
    change a (MvPowerSeries.map (algebraMap ℝ ℂ) (MvPowerSeries.C (c ω))) = _
    rw [MvPowerSeries.map_C]
    exact a.commutes _
  rw [h.sample_lift hr a ω,map_mul (complexSeries ι),map_mul a,he,coeff_C_mul,coeff_C_mul,hp ω a ha n hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
