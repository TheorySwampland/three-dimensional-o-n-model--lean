module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Double
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common prediction radius for both magnetic readings permits arbitrary translations of the outer source bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}

structure Holes (F : Frame) (z : Site) (u P : ℝ) : Prop where
  radius : 0 < u
  apart : 8*u ≤ ‖F.position z‖
  large : 5 ≤ Count.inner (exp F.t) u
  fits : ∀ b : Hole, b.n = Count.inner (exp F.t) u → F.Fits b u
  bounded : IsBoundedObservable F.A
  support : DependsOn F.A (box (Count.inner (exp F.t) u) : Set Site)
  price : prediction F.A (Count.inner (exp F.t) u) ≤ P

def pair (F : Frame) (z : Site) := F.A * shift z F.A

namespace Holes

variable (h : Holes F z u P)

def boxAt (i : Fin 2) : Hole :=
  ⟨![0,z] i,Count.inner (exp F.t) u,F.A,h.large,h.bounded,h.support⟩

theorem product (X : Observable) :
    Price.bundle h.boxAt Finset.univ X = pair F z * X := by
  funext σ
  have h₀ : StatisticalMechanics.shift 0 σ = σ := by funext i; simp [StatisticalMechanics.shift]
  simp only [Price.bundle,Fin.prod_univ_two,Hole.value,boxAt,Matrix.cons_val_zero,
    Matrix.cons_val_one,Function.comp_apply,h₀]
  rfl

theorem cost (hD : 0 ≤ D) : (∏ i, D*(h.boxAt i).charge) ≤ (D*P)^2 := by
  rw [Fin.prod_univ_two,pow_two]
  have ht : 0 ≤ D*P := mul_nonneg hD ((prediction_nonneg ..).trans h.price)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.price hD) (mul_le_mul_of_nonneg_left h.price hD)
    (mul_nonneg hD (h.boxAt 1).charge_nonneg) ht

theorem disjoint (hρ : 0 < F.ρ) :
    Pairwise (fun i j => Disjoint (h.boxAt i).guard (h.boxAt j).guard) := by
  have hd : Disjoint (h.boxAt 0).guard (h.boxAt 1).guard := by
    refine Finset.disjoint_left.mpr (fun i hi hj => ?_)
    have h₀ := (h.fits (h.boxAt 0) rfl).close hi
    have h₁ := (h.fits (h.boxAt 1) rfl).close hj
    change dist (F.position i) (F.position 0) + _ ≤ _ at h₀
    change dist (F.position i) (F.position z) + _ ≤ _ at h₁
    rw [Frame.position_zero] at h₀
    have he := dist_triangle_left (F.position z) 0 (F.position i)
    rw [dist_zero_right (F.position z)] at he
    linarith only [h₀,h₁,h.apart,h.radius,hρ,exp_pos (-F.t),he]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hd
  · exact hd.symm
  exact False.elim (hij rfl)

theorem blank (hf : PositiveSource f B) : ∀ i, Vacant F (empty F z u f) (h.boxAt i) := by
  intro i
  refine vacant_blank (g := f) (h.fits _ rfl) h.radius ?_ (empty_source hf F z u).nonneg
  fin_cases i
  · exact empty_left hf F z u
  exact empty_right hf F z u

end Holes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
