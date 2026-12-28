module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Pair

/-! At a fixed field the radial correction vanishes. Consequently
one nonzero time test for each localized distribution of radius
ratios is enough. The two refinements may use different indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio

open Filter MeasureTheory Set Real
open scoped Topology
open Potential (Column Delay cutoff speed tested Reads)


variable {X : Type*} [TopologicalSpace X] {K : Set X} {Y : ℝ → X} {S : ℝ → X → X}
    {P : X} {δ m : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {I : Set ℝ} {F : ℕ → ℝ → ℝ}
    {D : Delay} {E : Potential.Experiment K} {C T : ℝ}

def mass (T : ℝ) (n : ℕ) : ℝ := ∫ s in (0:ℝ)..T, cutoff T n s

theorem fixed_reading (h : Column Y K S δ V D E C) (hy : Trajectory Y K)
    (hi : Increment K S m δ) (hv : PairLimit Y K S m V) (hp : P ∈ fixed K S)
    (hT : 0 < T) (n : ℕ) :
    Tendsto (fun j => E.reading T n j P) atTop (𝓝 (mass T n * m P)) := by
  obtain ⟨t,ht,hP⟩ := (hy.mem P).mp hp.1
  obtain ⟨σ,f,hσ,_,hf,he⟩ := h.extract t P hp.1 ht hP
  have hl : Reads V t (fun s => m (S s P)) := hv t P hp.1 ht hP
  have h₁ : f = fun _ => m P := (hf.unique (hl.comp hσ)).trans
    (funext fun s => congrArg m (hp.2 s))
  have h₂ : speed S δ P = fun _ => 0 := by
    funext s
    rw [speed,(hi.fixed_subset_equality hp).2 s,mul_zero]
  have hg : D.signal f (speed S δ P) = fun _ => m P := by
    funext s
    rw [Potential.Delay.signal,h₁,h₂,D.average_const,mul_zero,sub_zero]
  have hh := he T hT n
  rw [hg,tested,intervalIntegral.integral_mul_const] at hh
  exact hh

/-- The whole-loop normalization uses the impulse without the
factor of one half present in the pressure column. -/
def Tests (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) (δ : X → ℝ)
    (V : ℕ → ℝ → ℝ → ℝ) (P : X) (I : Set ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ κ ∈ I, ∀ U ∈ 𝓝[I] κ,
    ∃ (ρ : ProbabilityMeasure ℝ) (D : Delay) (E : Potential.Experiment K)
      (C T : ℝ) (n : ℕ) (i j : ℕ → ℕ),
      (∀ᵐ v ∂ρ.toMeasure, v ∈ I ∩ U) ∧ Column Y K S δ V D E C ∧
      0 < T ∧ 0 < mass T n ∧ Tendsto i atTop atTop ∧ Tendsto j atTop atTop ∧
      ∀ᶠ k in atTop, Integrable (F (i k)) ρ.toMeasure ∧
        mass T n * (∫ v, F (i k) v ∂ρ.toMeasure) = E.impulse T n P - E.cap T n (j k) P

theorem Tests.averaged (ht : Tests Y K S δ V P I F)
    (hy : Trajectory Y K) (hi : Increment K S m δ) (hv : PairLimit Y K S m V)
    (hp : P ∈ fixed K S) : Averaged I F (m P) := by
  intro κ hκ U hU
  obtain ⟨ρ,D,E,C,T,n,i,j,hρ,hc,hT,ha,hi',hj,hg⟩ := ht κ hκ U hU
  have hlim : Tendsto (fun k => ∫ v, F (i k) v ∂ρ.toMeasure) atTop (𝓝 (2*m P)) := by
    have h := (((fixed_reading hc hy hi hv hp hT n).comp hj).const_mul
      (2:ℝ)).div_const (mass T n)
    rw [show 2 * (mass T n * m P) / mass T n = 2 * m P by field_simp] at h
    refine h.congr' ?_
    filter_upwards [hg] with k hk
    rw [Function.comp_apply,Potential.Experiment.reading,← hk.2]
    field_simp
  refine ⟨ρ,hρ,fun ε hε => ?_⟩
  intro hnot
  obtain ⟨k,hk,hd,hno⟩ := (hg.and ((Metric.tendsto_nhds.mp hlim ε hε).and
    (hi'.eventually hnot))).exists
  exact hno ⟨hk.1,by rwa [Real.dist_eq] at hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio
end
