module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Expansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! All magnetic colors use the same lattice positions. A maximizing color
retains its witness radii after summing the full magnetic slot list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal mass exponent gain)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
  {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
  {k M : ℕ} {X : Config 2 (k+k)}

open NonGaussian.Threshold (boxDensity boxDensity_pos)
open Equator.Rigid (factor)
open Forest (pinnedSites colour tone isHot)

variable {R n : ℕ} {A C : ℝ}

def component (ν : State) (M R : ℕ) (x : Fin n → LatticeBond)
    (y : Fin (k+k) → LatticeBond) (c : Fin (k+k) → Fin 2) :=
  ∫ σ, colour ν (Unit.T ν) (M+1) R 12 (Sum.elim x y) isHot (tone n c) Finset.univ σ ∂ν.toMeasure

theorem combine (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hx : ∀ i, Collision.cell (reciprocal R hR) (X i) ∈ box R)
    (hA : 0 < A) (hp : factor ν S p R hR * boxDensity ν R ≤ A)
    (x : Fin n → LatticeBond)
    (h : ∀ c, Forest.Envelope R 12 (11/4) C (Sum.elim x (pinnedSites R hR X))
      (component ν M R x (pinnedSites R hR X) c)) :
    Forest.Envelope R 12 (11/4) (2*(1+A)*C) (Sum.elim x (pinnedSites R hR X))
      (kernel ν S p M R hR X x) := by
  let y := pinnedSites R hR X
  let f := component ν M R x y
  obtain ⟨d,hd,he⟩ := Forest.Color.normalized hν S p hR X hx
  have hw : kernel ν S p M R hR X x = ∑ c, d c * f c := by
    unfold kernel
    have hw' (σ : SpinConfiguration 2) :
        Dose.Cumulant.corrected ν (Unit.T ν) (M+1) R 12 x Finset.univ σ *
          insertion ν S p R hR X σ =
        ∑ c, d c * colour ν (Unit.T ν) (M+1) R 12 (Sum.elim x y) isHot (tone n c)
          Finset.univ σ := by
      rw [he,Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Forest.colour_word,mul_left_comm]
      rfl
    simp_rw [hw']
    rw [integral_finsetSum _ (fun c _ =>
      (Forest.integrable_colour ν (Unit.T ν) (M+1) R 12 x y c).const_mul _)]
    exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun c => |f c|) Finset.univ_nonempty
  apply (h i).scale _ (by positivity)
  rw [hw]
  have hf : 0 ≤ factor ν S p R hR := sq_nonneg _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => A^k * |f i|) (fun c hc => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul ((hd c).trans (pow_le_pow_left₀
      (mul_nonneg hf (boxDensity_pos hν hR).le) hp k)) (hm c hc) (abs_nonneg _) (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc,Finset.card_univ,Fintype.card_fun,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (abs_nonneg _)
  · exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  exact (pow_le_pow_left₀ hA.le (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right hA.le) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end
