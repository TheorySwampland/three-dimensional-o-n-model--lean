module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Product
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

/-! Local regions for moving a magnetic insertion. Its update always
uses the box at the original centre, including for a lattice difference. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Synchronous Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed.Construction.Displacement (add_mem step_mem)
open Critical (mem_box_norm)
open Pairing (leg leg_apply)
open Determinant (predict predict_depends)
open Direction (moment)
open scoped ENNReal

variable {ν : State} {s : ℕ} {v u : Site} {k : Fin 2} {R β : ℝ} {X : Reading}

theorem support_quarter (hs : 8 ≤ s) (hx : DependsOn X (box (s/8) : Set Site)) :
    DependsOn X (box (s/4-1) : Set Site) :=
  hx.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))

theorem disjoint_quarter (hs : 8 ≤ s) (hv : ‖v‖ = (s:ℝ)) :
    Disjoint (neighborhood (box (s/4-1))) (move v (box (s/4-1))) := by
  have ht : neighborhood (box (s/4-1)) ⊆ box (s/4) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s/4)] using
      Critical.Activation.neighborhood_box (s/4-1)
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have ha : z - v ∈ box (s/4-1) := (mem_move v _).mp (by simpa using hz')
  have he := (norm_sub_le z (z-v)).trans (add_le_add (mem_box_norm.mp (ht hz)) (mem_box_norm.mp ha))
  rw [sub_sub_cancel,hv] at he
  have hu : s ≤ s/4 + (s/4-1) := by exact_mod_cast he
  omega

theorem inside_quarter (hs : 8 ≤ s) (hv : ‖v‖ = (s:ℝ)) (hR : 3*s ≤ R) :
    box (s/4-1) ⊆ Bond.ball R ∧ move v (box (s/4-1)) ⊆ Bond.ball R := by
  have hh : box (s+(s/4-1)) ⊆ Bond.ball R :=
    Bond.box_subset_ball ((show 2*((s+(s/4-1):ℕ):ℝ) < 3*s by
      exact_mod_cast (by omega : 2*(s+(s/4-1)) < 3*s)).trans_le hR)
  refine ⟨(Critical.Cut.box_subset (Nat.le_add_left _ _)).trans hh,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  exact hh (add_mem (mem_box_norm.mpr hv.le) hy)

theorem leg_depends {A : Set Site} (ν : State) (s : ℕ) (k : Fin 2) (h : v ∈ A) :
    DependsOn (leg ν s v k) A := by
  intro σ τ hst
  rw [leg_apply,leg_apply,hst _ h]

theorem leg_step_depends (ν : State) (s : ℕ) (v : Site) (k : Fin 2)
    (hs : 16 ≤ s) (hu : u ∈ box (s/8)) (d : Fin 3) :
    DependsOn (leg ν s (v + u + Pi.single d 1) k - leg ν s (v + u) k)
      (move v (box (s/4-1)) : Set Site) := by
  have h₁ : v + u + Pi.single d 1 ∈ move v (box (s/4-1)) := by
    rw [add_assoc]
    exact Finset.mem_map.mpr ⟨_,Critical.Cut.box_subset (by omega : s/8+1 ≤ s/4-1)
      (add_mem hu (step_mem d)),rfl⟩
  have h₂ : v + u ∈ move v (box (s/4-1)) :=
    Finset.mem_map.mpr ⟨_,Critical.Cut.box_subset (by omega : s/8 ≤ s/4-1) hu,rfl⟩
  intro σ τ hst
  simp only [ContinuousMap.sub_apply,leg_depends ν s k h₁ hst,leg_depends ν s k h₂ hst]

theorem product_support (hs : 8 ≤ s) (hv : ‖v‖ = (s:ℝ))
    (hx : DependsOn X (box (s/8) : Set Site)) :
    DependsOn (predict β (Bond.ball (3*s)) (X * leg ν s v k))
      (Bond.ball (4*s) : Set Site) := by
  have h₁ : neighborhood (Bond.ball (3*s)) ⊆ Bond.ball (4*s) := by
    intro z hz
    by_cases h : z ∈ Bond.ball (3*s)
    · exact Bond.ball_mono (by linarith only [Nat.cast_nonneg (α := ℝ) s]) h
    have he := (Bond.Single.Barrier.norm_wall (Finset.mem_sdiff.mpr ⟨hz,h⟩)).2
    exact Bond.mem_ball.mpr (he.trans_le (by linarith only [show 8 ≤ (s:ℝ) by exact_mod_cast hs]))
  have h₂ : box s ⊆ Bond.ball (4*s) := Bond.box_subset_ball (by
    linarith only [show 8 ≤ (s:ℝ) by exact_mod_cast hs])
  have h₃ := hx.mono (Finset.coe_subset.mpr ((Critical.Cut.box_subset
    (by omega : s/8 ≤ s)).trans h₂))
  have h₄ : DependsOn (leg ν s v k) (Bond.ball (4*s) : Set Site) :=
    leg_depends ν s k (h₂ (mem_box_norm.mpr hv.le))
  refine predict_depends ?_ h₁
  intro σ τ hst
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,h₃ hst,h₄ hst]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
