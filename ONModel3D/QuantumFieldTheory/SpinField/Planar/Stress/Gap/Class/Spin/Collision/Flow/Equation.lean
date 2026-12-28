module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative of the cubic normalization cancels the scalar
part of the stress action along the conformal path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Tower.Charge (tensorAction)
open scoped Topology ContDiff

variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {a b : ι} {u z : Point 2} {r t : ℝ}

def sample (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (a b : ι)
    (p z : Point 2) : Components :=
  fun s => H 3 ![τ s,a,b] ![p,0,z]

def normalized (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (a b : ι)
    (u z : Point 2) (r t : ℝ) : Components :=
  t^3 • sample H τ a b (path u z r t) z

theorem tensor_path (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (a b : ι)
    (u z : Point 2) (r t : ℝ) (s : Fin 3 × Fin 3) :
    let p := path u z r t
    let x := shift u z r t
    let J := sample H τ a b p z
    tensorAction H τ ![τ s,a,b] ![p,0,z] (field z) 0 (Insertion.pair s) =
      t * fderiv ℝ (H 3 ![τ s,a,b]) ![p,0,z]
        (Pi.single 0 (x + t • drift (inversion z) x)) +
      (3 * J s + t * effect (inversion z) x J s) := by
  intro p x J
  rw [tensorAction,← field_effect z x t J s,add_assoc]
  have he (c : ι) : Function.update ![τ s,a,b] 0 c = ![c,a,b] := by
    funext i
    fin_cases i <;> simp
  simp only [Matrix.cons_val_zero,he]
  unfold p
  rw [path_field,Pi.single_smul,map_smul,smul_eq_mul]
  rfl

theorem config_deriv (hr : raw u z r t ≠ 0) :
    let x := shift u z r t
    HasDerivAt (fun q => (![path u z r q,0,z] : Config 2 3))
      (Pi.single 0 (x + t • drift (inversion z) x)) t := by
  intro x
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.single_eq_same]
    exact path_deriv hr
  | succ i =>
    simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    exact hasDerivAt_const _ _

private theorem cubic {f : ℝ → ℝ} {d e : ℝ} (hd : HasDerivAt f d t)
    (he : t*d + (3*f t + t*e) = 0) :
    HasDerivAt (fun s => s^3 * f s) (-(t^3 * e)) t := by
  have hp : HasDerivAt (fun s : ℝ => s^3) (3*t^2) t := by
    simpa using! (hasDerivAt_id' t).pow 3
  have h : 3*t^2 * f t + t^3 * d = -(t^3 * e) := by
    linarith only [congrArg (fun x => t^2*x) he]
  rw [← h]
  exact hp.fun_mul hd

theorem equation (hH : PointSource.Joint ν Y H) (hr : raw u z r t ≠ 0)
    (hi : Function.Injective (![path u z r t,0,z] : Config 2 3))
    (he : ∀ s, tensorAction H τ ![τ s,a,b] ![path u z r t,0,z] (field z) 0
      (Insertion.pair s) = 0) :
    HasDerivAt (normalized H τ a b u z r)
      (-effect (inversion z) (shift u z r t) (normalized H τ a b u z r t)) t := by
  refine hasDerivAt_pi.mpr fun s => ?_
  have hd := (hH.analytic ![τ s,a,b] hi).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (config_deriv hr)
  have h := he s
  rw [tensor_path] at h
  simp only [normalized,Pi.neg_apply,effect_smul,Pi.smul_apply,smul_eq_mul]
  exact cubic hd h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
