module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path
import Mathlib.Tactic.Linarith

/-! A path joining centers of overlapping weights uses at most
three unit steps. Every intermediate point lies in the same small
cube, so the forward difference estimates apply in either direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Stress.Fixed.Construction
open Displacement renaming step → axisStep

theorem path {E : Type*} [NormedAddCommGroup E] (g : Site → E) {D : ℝ}
    (hD : 0 ≤ D) (hs : ∀ z ∈ box 1, ∀ i, ‖g (z + axisStep i) - g z‖ ≤ D)
    {w : Site} (hw : w ∈ box 1) :
    ‖g w - g 0‖ ≤ 3*D := by
  have aux (u : Site) (hu : u ∈ box 1) : ‖g u - g 0‖ ≤ (Displacement.steps u : ℝ)*D := by
    induction u using WellFounded.induction (measure Displacement.steps).wf with
    | h u ih =>
      by_cases h0 : u = 0
      · rw [h0,sub_self,norm_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hD
      obtain ⟨v,hv,hstep,i,h⟩ := Displacement.before hu h0
      have hn : ‖g u - g v‖ ≤ D := by
        rcases h with h|h
        · rw [← h]
          exact hs _ hv _
        rw [← h,norm_sub_rev]
        exact hs _ hu _
      have hlt : Displacement.steps v < Displacement.steps u := by omega
      rw [← hstep,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add hn (ih v hlt hv))
  have h : Displacement.steps w ≤ 3 := by simpa using Displacement.steps_le hw
  exact (aux _ hw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hD)

theorem adjacent (a : Spacing) (Q : Site → Point 2 → ℝ) (D : ℝ)
    (hQ : ∀ z, ContDiff ℝ ∞ (Q z)) (hD : 0 ≤ D)
    (he : ∀ z i p, ‖p-point a z‖ ≤ 5*a.val → ∀ k ≤ 4,
      ‖iteratedFDeriv ℝ k (fun x => Q (z+axisStep i) x - Q z x) p‖ ≤ D*a.val^(4-k))
    (z w : Site) (p : Point 2) (hw : w-z ∈ box 1) (hp : ‖p-point a z‖ ≤ 4*a.val)
    (k : ℕ) (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (fun x => Q z x - Q w x) p‖ ≤ (3*D)*a.val^(4-k) := by
  have hv (u : Site) : ContDiffAt ℝ k (Q u) p := ((hQ u).of_le (by simp)).contDiffAt
  let T (u : Site) := iteratedFDeriv ℝ k (Q (z+u)) p
  have hm : 0 ≤ D*a.val^(4-k) := mul_nonneg hD (pow_nonneg a.property.le _)
  have hs (u : Site) (hu : u ∈ box 1) (i : Fin 3) :
      ‖T (u+axisStep i) - T u‖ ≤ D*a.val^(4-k) := by
    have hh : ‖p - point a (z+u)‖ ≤ 5*a.val := by
      have hb := mem_box_norm.mp hu
      rw [Nat.cast_one] at hb
      refine (norm_sub_le_norm_sub_add_norm_sub _ (point a z) _).trans ?_
      rw [point_sub,norm_sub_rev z (z+u),add_sub_cancel_left]
      linarith only [hp,mul_le_mul_of_nonneg_left hb a.property.le,show 0 < a.val from a.property]
    have ht := he (z+u) i p hh k hk
    rw [fun_iteratedFDeriv_sub_apply (hv _) (hv _),add_assoc] at ht
    exact ht
  have ht := path T hm hs hw
  simp only [T,add_sub_cancel,add_zero] at ht
  rw [fun_iteratedFDeriv_sub_apply (hv _) (hv _),norm_sub_rev,mul_assoc]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
