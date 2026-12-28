module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Positive

/-! Update the spectator legs in separate cubes. A single exterior
test then costs a product of ordinary magnetic arm bounds. The
selected leg and the local insertion are left unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian MeasureTheory Stress.Fixed Finset
open Construction (Apart boxWord wall_dependsOn integral_boxWord_wall)
open Construction.Displacement (origin_mem)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → recenter
open Thermal.Dose (arm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    (l : Fin n → Fin 2) (x : Fin n → Site) (j : Fin n)

def spin (c : Fin 2) : Observable := fun σ => (σ 0).val c

theorem spin_local (c : Fin 2) (r : ℕ) : DependsOn (spin c) (box r : Set Site) := by
  intro σ τ he
  rw [spin,spin,he _ (origin_mem _)]

def wall (r : ℕ) (c : Fin 2) : Observable :=
  gibbsAverage (box (r-1)) (spin c)

def outside (r : ℕ) : Observable :=
  fun σ => ∏ i ∈ univ.erase j, wall r (l i) (recenter (x i - x j) σ)

theorem outside_bound (r : ℕ) (σ : SpinConfiguration 2) :
    |outside l x j r σ| ≤ arm betaChi (box (r-1)) 0 ^ (n-1) := by
  rw [outside, abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => Stress.Fixed.Shell.Arm.single (origin_mem (r-1)) (l i)
      (recenter (x i - x j) σ))).trans_eq ?_
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem outside_bounded (r : ℕ) : IsBoundedObservable (outside l x j r) :=
  ⟨Finset.measurable_fun_prod _ fun i _ =>
    (((coordinate_bounded 0 (l i)).gibbsAverage (box (r-1))).translate (x i - x j)).1,
    _, outside_bound l x j r⟩

theorem outside_depends (hr : 0 < r) (hx : Apart x r) :
    DependsOn (outside l x j r) (box (r-1) : Set Site)ᶜ := by
  intro σ τ he
  refine prod_congr rfl fun i hi =>
    wall_dependsOn hr (coordinate_bounded 0 (l i)).1 (spin_local (l i) r) ?_
  intro z hz
  apply he
  intro hw
  have hu : z ∈ box r := sdiff_subset hz
  apply hx.outside (ne_of_mem_erase hi).symm hu
  rw [show x i + z - x j = (x i - x j) + z by abel]
  exact Cut.box_subset (by omega) hw

theorem outside_integral (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hx : Apart x r) {Y : Observable}
    (hY : IsBoundedObservable Y) (hs : DependsOn Y (box r : Set Site)) :
    (∫ σ, Y σ * rest l x j σ ∂ν.toMeasure) =
      ∫ σ, Y σ * outside l x j r σ ∂ν.toMeasure := by
  let p := fun i => x i - x j
  let F : Fin n → Observable := fun i => if i = j then Y else spin (l i)
  have hF (i) : IsBoundedObservable (F i) := by
    unfold F
    split
    · exact hY
    · exact coordinate_bounded _ _
  have hS (i) : DependsOn (F i) (box r : Set Site) := by
    unfold F
    split
    · exact hs
    · exact spin_local _ _
  have hp : Apart p r := by
    intro i k hik
    simpa only [p,dist_sub_right] using hx hik
  have h := integral_boxWord_wall hν hr hp hF hS
  have ht (σ : SpinConfiguration 2) : recenter (p j) σ = σ := by
    funext i
    simp [recenter,p]
  have h₁ : boxWord p F = fun σ => Y σ * rest l x j σ := by
    funext σ
    rw [boxWord, ← mul_prod_erase _ _ (mem_univ j), ht, show F j = Y by simp [F]]
    refine congrArg (Y σ * ·) (prod_congr rfl fun i hi => ?_)
    simp [F,ne_of_mem_erase hi,spin,recenter,p]
  have h₂ : boxWord p (fun i => gibbsAverage (box (r-1)) (F i)) =
      fun σ => gibbsAverage (box (r-1)) Y σ * outside l x j r σ := by
    funext σ
    rw [boxWord, ← mul_prod_erase _ _ (mem_univ j), ht, show F j = Y by simp [F]]
    refine congrArg (gibbsAverage (box (r-1)) Y σ * ·) (prod_congr rfl fun i hi => ?_)
    rw [show F i = spin (l i) from ite_eq_right (ne_of_mem_erase hi)]
    rfl
  rw [h₁,h₂] at h
  refine h.trans (integral_gibbsAverage_mul (StatisticalMechanics.free_isGibbs hν) hY
    (outside_bounded l x j r) ?_)
  intro σ η
  exact outside_depends l x j hr hx (fun _ hi => dite_eq_right hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
