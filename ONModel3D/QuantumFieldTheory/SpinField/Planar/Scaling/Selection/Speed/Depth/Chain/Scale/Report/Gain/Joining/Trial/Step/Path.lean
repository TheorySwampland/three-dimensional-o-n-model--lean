module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Draw

/-! Integrate a test over the input pair, phase, and both records of the sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (payment payment_mono payment_add payment_scale payment_sum)
open scoped Classical

variable {Ω Θ V I : Type} [Fintype Ω] [Fintype Θ] {R : ℕ}
    {θ : Law Θ} {T : Θ → Pairing V Ω R}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {F G : Θ → Ω → Ω → ℝ}

/-- Expectation over the phase and sample, at a given pair of coarse words. -/
def run (θ : Law Θ) (T : Θ → Pairing V Ω R) (F : Θ → Ω → Ω → ℝ)
    (y z : Word V (8*R)) : ℝ := θ.mean fun t => (T t y z).mean (F t)

theorem run_nonneg (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (h : ∀ t x w, 0 ≤ F t x w) (y z : Word V (8*R)) : 0 ≤ run θ T F y z :=
  θ.mean_nonneg fun t => (T t y z).nonnegative (h t)

theorem run_sub (θ : Law Θ) (T : Θ → Pairing V Ω R) (F G : Θ → Ω → Ω → ℝ)
    (y z : Word V (8*R)) :
    run θ T (fun t x w => F t x w - G t x w) y z = run θ T F y z - run θ T G y z := by
  unfold run
  simp only [Sample.sub,Law.mean_sub]

theorem run_sum (θ : Law Θ) (T : Θ → Pairing V Ω R) (S : Finset I)
    (F : I → Θ → Ω → Ω → ℝ) (y z : Word V (8*R)) :
    run θ T (fun t x w => ∑ i ∈ S, F i t x w) y z = ∑ i ∈ S, run θ T (F i) y z := by
  unfold run
  simp only [Sample.sum,Law.mean_sum]

variable [Fintype V]

/-- Integrate a phase-dependent test against the entire trial. -/
def cost (θ : Law Θ) (T : Θ → Pairing V Ω R) (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (F : Θ → Ω → Ω → ℝ) := payment ξ (run θ T F)

theorem phase_swap {X : Type} [Fintype X] (θ : Law Θ) (ζ : X → X → ℝ) (A : Θ → X → X → ℝ) :
    payment ζ (fun y z => θ.mean fun t => A t y z) = θ.mean (fun t => payment ζ (A t)) := by
  unfold payment
  rw [θ.mean_sum univ (fun y t => ∑ z, ζ y z * A t y z)]
  refine sum_congr rfl fun y _ => ?_
  rw [θ.mean_sum univ (fun z t => ζ y z * A t y z)]
  exact sum_congr rfl fun z _ => (θ.mean_const_mul (ζ y z) (fun t => A t y z)).symm

theorem cost_swap (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (F : Θ → Ω → Ω → ℝ) :
    cost θ T ξ F = θ.mean (fun t => payment ξ (fun y z => (T t y z).mean (F t))) :=
  phase_swap θ ξ (fun t y z => (T t y z).mean (F t))

theorem cost_mono (hξ : ∀ y z, 0 ≤ ξ y z)
    (he : ∀ y z, ξ y z ≠ 0 → ∀ t x w, (T t y z).prob x w ≠ 0 → F t x w ≤ G t x w) :
    cost θ T ξ F ≤ cost θ T ξ G :=
  payment_mono hξ fun y z hy => θ.mean_mono fun t => (T t y z).mono (he y z hy t)

theorem cost_nonneg (hξ : ∀ y z, 0 ≤ ξ y z) (h : ∀ t x w, 0 ≤ F t x w) :
    0 ≤ cost θ T ξ F :=
  sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (hξ y z) (run_nonneg θ T h y z)

theorem cost_add (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (F G : Θ → Ω → Ω → ℝ) :
    cost θ T ξ (fun t x w => F t x w + G t x w) = cost θ T ξ F + cost θ T ξ G := by
  rw [cost_swap]
  simp only [Sample.add,payment_add,Law.mean_add,cost_swap]

theorem cost_scale (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (b : ℝ) (F : Θ → Ω → Ω → ℝ) :
    cost θ T ξ (fun t x w => b * F t x w) = b * cost θ T ξ F := by
  simp only [cost_swap,Sample.scale,payment_scale,Law.mean_const_mul]

theorem cost_sum (θ : Law Θ) (T : Θ → Pairing V Ω R) (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (S : Finset I) (F : I → Θ → Ω → Ω → ℝ) :
    cost θ T ξ (fun t x w => ∑ i ∈ S, F i t x w) = ∑ i ∈ S, cost θ T ξ (F i) := by
  unfold cost
  rw [← payment_sum ξ S (fun i => run θ T (F i))]
  exact congrArg (payment ξ) (funext fun y => funext fun z => run_sum θ T S F y z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
