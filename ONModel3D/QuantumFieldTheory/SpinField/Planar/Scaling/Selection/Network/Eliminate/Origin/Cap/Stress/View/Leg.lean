module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Branch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moved price of one magnetic leg uses dilation invariance of this law alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric MvPolynomial
open Critical.Interaction (UnitTwoPoint)
open Stress (magneticExtension)
open Stress.Geometry (radius_neg)
open Current.Multiple (norm_le_radius)
open Collision.Ring (radius_le_two_norm)
open Equator.Rigid (normalizedKernel Measured)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- One field has a common price in every ball which contains it well
inside. The dependence on the radius is the dimension of the field. -/
theorem leg_moved_of_fixed (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} (hS : IsRawField F) (hp : p ≠ 0) (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q)
    (hQ : Q ∈ clusterLaws ν F p) (hU : UnitTwoPoint (normalizedKernel Q) Δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (l : Fin 2) (x c : Point 2) (r : ℝ), 0 < r → radius (x - c) ≤ r/4 →
      Moved hν F p Q Δ (r^Δ • X (l,x)) c r A := by
  obtain ⟨C,hC,hc⟩ := branch hν
  have hclean (l : Fin 2) : (X (l,(0 : Point 2)) : Table) ∈ Clean (Ball 0 (1/64)) := by
    have he : (X (l,(0 : Point 2)) : Table) = word {(l,0)} := by rw [word,Finset.prod_singleton]
    rw [he]
    refine clean_word (fun v hv => ?_) (by simp)
    rw [Finset.mem_singleton.mp hv]
    change radius ((0 : Point 2) - 0) < 1/64
    rw [sub_self]
    simp [radius]
  choose A hA using fun l => moved_exists_of_fixed (hν := hν) hS hp hw hQ hU (hclean l)
  have hA' (l) : 0 ≤ A l := (hA l).nonneg (by norm_num) hQ
  refine ⟨C * ∑ l, A l,by have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hA' l; positivity,?_⟩
  intro l x c r hr hx
  have h₁ := (hA l).zoom (v := x) hr (hclean l)
  have he : zoom Δ x r (X (l,(0 : Point 2))) = r^Δ • X (l,x) := by
    rw [zoom,push_X,smul_eq_C_mul,smul_zero,add_zero]
  rw [he,smul_zero,add_zero] at h₁
  have hcl : (r^Δ • X (l,x) : Table) ∈ Clean (Ball x (r*(1/64))) := by
    refine Submodule.smul_mem _ _ ?_
    have he : (X (l,x) : Table) = word {(l,x)} := by rw [word,Finset.prod_singleton]
    rw [he]
    refine clean_word (fun v hv => ?_) (by simp)
    rw [Finset.mem_singleton.mp hv]
    change radius (x - x) < r*(1/64)
    rw [sub_self]
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    rw [hz]
    positivity
  have h₂ := hc hQ (fun _ : Fin 1 => x) (fun _ => r*(1/64)) (fun _ => A l)
    (fun _ => r^Δ • X (l,x)) hr (fun _ => by positivity) (fun _ => hcl)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hx)
    (fun _ => by linarith only [hr]) (fun _ => h₁)
  rw [Finset.univ_unique,Finset.prod_singleton,Finset.prod_singleton,pow_one] at h₂
  refine h₂.mono (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Finset.single_le_sum (fun l _ => hA' l) (Finset.mem_univ l)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
