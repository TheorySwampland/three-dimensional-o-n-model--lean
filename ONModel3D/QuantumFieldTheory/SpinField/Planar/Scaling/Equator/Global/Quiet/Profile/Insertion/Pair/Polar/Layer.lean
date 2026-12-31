module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An annular average of first moments is taken on the original
lattice. The weight need only be invariant under the cube group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical NonGaussian MeasureTheory Real Set Stress.Fixed Stress.Fixed.Construction
open Rigid.Special.WallFilter (Scalar Polar)
open Mesh.Grid.Cube (sites direction_unit)
open Rigid.Special.Source.Flux (sites_add position_cubic)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

structure Radial (F : Frame) (r : ℝ) (w : Site → ℝ) : Prop where
  support : ∀ z, w z ≠ 0 → ‖F.position z‖ ∈ Icc r (2*r)
  bound : ∀ z, |w z| ≤ 1
  cubic : ∀ (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (z : Site), w (sites p a z) = w z

def ringMoment (F : Frame) (w : Site → ℝ) (i : Fin 3) (z : Site) :=
  w z * F.position z i * ((exp F.t)^3)⁻¹

def vectorLayer (F : Frame) (n : ℕ) (w : Site → ℝ) (i : Fin 3) :=
  Count.layer n (F.ringMoment w i) F.A * F.A

variable {F : Frame} {n : ℕ} {r : ℝ} {w : Site → ℝ}

theorem Radial.moment_le (h : F.Radial r w) (hr : 0 < r) (i : Fin 3) (z : Site) :
    |F.ringMoment w i z| ≤ 2*r * ((exp F.t)^3)⁻¹ := by
  by_cases hz : w z = 0
  · simp only [ringMoment,hz,zero_mul,abs_zero]
    positivity
  have he : |F.position z i| ≤ ‖F.position z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) i
  rw [ringMoment,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < ((exp F.t)^3)⁻¹)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (h.bound z)).trans (he.trans (h.support z hz).2)) (by positivity)

theorem vectorLayer_sum (F : Frame) (n : ℕ) (w : Site → ℝ) (i : Fin 3) :
    F.vectorLayer n w i = ∑ z ∈ Count.annulus n, F.ringMoment w i z • F.interaction z := by
  simp only [vectorLayer,Count.layer,Finset.sum_mul,smul_mul_assoc,interaction]

theorem vectorLayer_bounded (hx : IsBoundedObservable F.A) (n : ℕ)
    (w : Site → ℝ) (i : Fin 3) : IsBoundedObservable (F.vectorLayer n w i) := by
  rw [vectorLayer_sum]
  exact IsBoundedObservable.finsetSum _ (fun z => ((hx.translate z).mul hx).smul _) _

theorem Radial.polar (h : F.Radial r w) (hx : Scalar F.A) (n : ℕ) :
    Polar (F.vectorLayer n w) := by
  constructor
  · intro i O σ τ e
    simp only [vectorLayer_sum,Finset.sum_apply,Pi.smul_apply,interaction,Pi.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have he : shift z F.A τ = shift z F.A σ :=
      hx.invariant O (moveSpin z σ) (moveSpin z τ) (fun x => e (z+x))
    rw [he,hx.invariant O σ τ e]
  intro σ p a i
  change F.vectorLayer n w (p i) (σ ∘ sites p a) = _
  have he (z : Site) : sites p a z ∈ Count.annulus n ↔ z ∈ Count.annulus n := by
    simp only [Count.annulus,Finset.mem_sdiff]
    exact and_congr (OrderedPhase.Wall.signedPermutation_stable p _ (direction_unit a) _ z)
      (not_congr (OrderedPhase.Wall.signedPermutation_stable p _ (direction_unit a) _ z))
  simp only [vectorLayer_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_bij' (fun z _ => sites p a z) (fun z _ => (sites p a).symm z)
    (fun z hz => (he _).mpr hz) ?_ (fun z _ => (sites p a).symm_apply_apply z)
    (fun z _ => (sites p a).apply_symm_apply z) ?_
  · intro z hz
    apply (he _).mp
    rwa [(sites p a).apply_symm_apply]
  intro z _
  have hm : moveSpin z (σ ∘ sites p a) = moveSpin (sites p a z) σ ∘ sites p a :=
    funext fun y => congrArg σ (sites_add p a z y)
  have hc (τ : SpinConfiguration 2) : F.A (τ ∘ sites p a) = F.A τ := hx.cubic τ p a
  simp only [interaction,Pi.mul_apply,shift,Function.comp_apply,hm,hc,ringMoment,h.cubic,position_cubic F p a]
  cases a i <;> simp [show Stress.direction true = 1 by rfl,
    show Stress.direction false = -1 by rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
