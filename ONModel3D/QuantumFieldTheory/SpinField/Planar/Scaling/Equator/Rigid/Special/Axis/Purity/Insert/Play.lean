module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Operators of the lattice plane that multiply a later function by a fixed
later function and shift it in time. Products, differences and powers of such
operators are of the same kind. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (lower upper)
open Stress.Fixed (IsBoundedObservable Observable)
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe observe_congr future_after_nonneg future_read
  Block)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)

theorem shift_lift (m n : ℕ) (σ : Config) :
    shift (lift m) (shift (lift n) σ) = shift (lift (n+m)) σ := by
  funext u
  change σ (lift n + (lift m + u)) = σ (lift (n+m) + u)
  rw [← add_assoc]
  congr 2
  simp only [lift,← Pi.single_add,Nat.cast_add]

theorem shift_zero (σ : Config) : shift (lift 0) σ = σ := by
  funext u
  change σ (lift 0 + u) = σ u
  simp [lift]

variable {ν : ProbabilityMeasure Config}

/-- The operator multiplies by G and moves the ket by n lattice levels. -/
structure Plays (S : Whole ν →L[ℂ] Whole ν) (n : ℕ) (G : Config → ℂ) : Prop where
  read : Measurable[observed 2 (upper 0 0)] G
  bounded : Bounded G
  act : ∀ (U : Config → ℂ) (_ : Measurable[observed 2 (upper 0 0)] U) (hm : Measurable U)
    (bU : Bounded U) (hm' : Measurable fun σ => G σ * U (shift (lift n) σ))
    (bU' : Bounded fun σ => G σ * U (shift (lift n) σ)),
    S (observe ν U hm bU) = observe ν (fun σ => G σ * U (shift (lift n) σ)) hm' bU'

namespace Plays

variable {S S' T : Whole ν →L[ℂ] Whole ν} {n m : ℕ} {G G' : Config → ℂ}

theorem later (h : Plays S n G) {U : Config → ℂ} (hU : Measurable[observed 2 (upper 0 0)] U) :
    Measurable[observed 2 (upper 0 0)] fun σ => G σ * U (shift (lift n) σ) :=
  h.read.mul (future_after_nonneg hU)

theorem later_bounded (h : Plays S n G) {U : Config → ℂ} (bU : Bounded U) :
    Bounded fun σ => G σ * U (shift (lift n) σ) := h.bounded.mul (bU.comp _)

theorem congr (h : Plays S n G) (he : G = G') : Plays S n G' := he ▸ h

theorem one : Plays (1 : Whole ν →L[ℂ] Whole ν) 0 (fun _ => 1) where
  read := measurable_const
  bounded := ⟨1,fun _ => by simp⟩
  act U hU hm bU hm' bU' := by
    rw [one_apply_eq_self]
    exact observe_congr (ν := ν) (funext fun σ => by rw [one_mul,shift_zero]) _ _ _ _

theorem mul (h' : Plays S' m G') (h : Plays S n G) :
    Plays (S' * S) (m+n) (fun σ => G' σ * G (shift (lift m) σ)) where
  read := h'.read.mul (future_after_nonneg h.read)
  bounded := h'.bounded.mul (h.bounded.comp _)
  act U hU hm bU hm' bU' := by
    have hl := h.later hU
    have hb := h.later_bounded bU
    rw [mul_apply_eq_comp,h.act U hU hm bU (hl.mono (observed_le 2 _) le_rfl) hb,
      h'.act _ hl (hl.mono (observed_le 2 _) le_rfl) hb
        ((h'.later hl).mono (observed_le 2 _) le_rfl) (h'.later_bounded hb)]
    exact observe_congr (ν := ν) (funext fun σ => by rw [shift_lift,mul_assoc]) _ _ _ _

theorem sub (h : Plays S n G) (h' : Plays S' n G') : Plays (S - S') n (fun σ => G σ - G' σ) where
  read := h.read.sub h'.read
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    obtain ⟨D,hD⟩ := h'.bounded
    exact ⟨C+D,fun σ => (norm_sub_le _ _).trans (add_le_add (hC σ) (hD σ))⟩
  act U hU hm bU hm' bU' := by
    rw [sub_apply,h.act U hU hm bU ((h.later hU).mono (observed_le 2 _) le_rfl) (h.later_bounded bU),
      h'.act U hU hm bU ((h'.later hU).mono (observed_le 2 _) le_rfl) (h'.later_bounded bU)]
    let p := (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto
    refine (map_sub p _ _).symm.trans (congrArg p ?_)
    refine (MemLp.toLp_sub _ _).symm.trans (MemLp.toLp_congr _ _ (.of_forall fun σ => ?_))
    exact (sub_mul (G σ) (G' σ) _).symm

/-- Readings in a box around height a, with the second plane at height a+b. -/
theorem sandwich (hν : IsFreeBoundaryState betaChi ν) {F : Observable} (hF : IsBoundedObservable F)
    {s a b : ℕ} (hd : DependsOn F {u : Site | |u 0| ≤ (s:ℤ)}) (ha : s ≤ a) (hb : s ≤ b) :
    Plays (Insert.sandwich hν hF a b) (a+b) (fun σ => (F (shift (lift a) σ) : ℂ)) where
  read := by
    refine Complex.measurable_ofReal.comp (measurable_observed (measurable_lift hF a) fun σ τ he =>
      hd fun u hu => he _ ?_)
    have := abs_le.mp (show |u 0| ≤ (s:ℤ) from hu)
    change 0 ≤ (lift a + u) 0
    simp only [lift,Pi.add_apply,Pi.single_eq_same]
    omega
  bounded := by
    obtain ⟨C,hC⟩ := hF.2
    exact ⟨C,fun σ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hC _⟩
  act U hU hm bU hm' bU' := sandwich_observe hν hF a b hd ha hb hU bU hm' bU'

/-- Pure time evolution. -/
theorem forward (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    Plays (Equator.Loop.Time.Light.Plane.forward hν ^ n) n (fun _ => 1) where
  read := measurable_const
  bounded := ⟨1,fun _ => by simp⟩
  act U hU hm bU hm' bU' := by
    have hl := future_after_nonneg (m := n) hU
    refine (future_read hν n U hU bU hl).symm.trans ?_
    exact observe_congr (ν := ν) (funext fun σ => (one_mul _).symm)
      (hl.mono (observed_le 2 _) le_rfl) hm' (bU.comp _) bU'

/-- A matrix on the first plane before a function of the later layers. -/
theorem block {hν : IsFreeBoundaryState betaChi ν} (Z : Block hν T) (h : Plays S n G) (hn : 1 ≤ n)
    (hG : Measurable[observed 2 (upper 0 1)] G) : Plays (T * S) n (fun σ => Z.value σ * G σ) where
  read := Z.future.mul h.read
  bounded := Z.bounded.mul h.bounded
  act U hU hm bU hm' bU' := by
    have hl : Measurable[observed 2 (upper 0 1)] fun σ => U (shift (lift n) σ) := by
      refine (Recovery.Plane.Sheet.Mirror.Time.translate_upper hU n).mono (observed_mono ?_) le_rfl
      intro u hu
      change (n:ℤ)+0 ≤ u 0 at hu
      change 1 ≤ u 0
      omega
    have hb := h.later_bounded bU
    have hg : Measurable[observed 2 (upper 0 1)] fun σ => G σ * U (shift (lift n) σ) := hG.mul hl
    rw [mul_apply_eq_comp,h.act U hU hm bU (hg.mono (observed_le 2 _) le_rfl) hb]
    refine (Z.apply_project _ hg hb).symm.trans ?_
    exact observe_congr (ν := ν) (funext fun σ => (mul_assoc _ _ _).symm)
      ((Z.future.mul (h.later hU)).mono (observed_le 2 _) le_rfl) hm' (Z.bounded.mul hb) bU'

end Plays

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
