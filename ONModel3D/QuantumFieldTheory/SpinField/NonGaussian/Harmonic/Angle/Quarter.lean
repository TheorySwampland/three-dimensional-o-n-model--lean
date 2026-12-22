module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.End
public import NonzeroQFT.AngularGeneration

/-! Real harmonic words inherit signed permutations of the lattice. In particular each plane orbit has the quarter turn as a period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePlaneRotation_mulVec_left
  coordinatePlaneRotation_mulVec_right coordinatePlaneRotation_mulVec_other)

variable [f.NeBot] (h : Limit.Joint ν η f v)

include h in
theorem cubic (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ a, ε a = 1 ∨ ε a = -1)
    (a : Fin k → Tag) (hx : Function.Injective x) (y : Config 2 k) (hy : Function.Injective y)
    (he : ∀ l j, y l j = (ε j:ℝ) * x l (π j)) :
    eval ν f v a y = eval ν f v a x := by
  let X := fun b => Spatial.index (v b) ∘ x
  let T := signedPermutation π ε
  have hl : Spatial.Lift f v X x := Spatial.lift_index h.grows x
  have hu : Spatial.Lift f v (fun b => T ∘ X b) y := by
    intro l
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [he,Spatial.point_apply,T,Function.comp_apply,signedPermutation,Int.cast_mul,mul_div_assoc]
    exact (hl.coord l (π j)).const_mul (ε j:ℝ)
  have hm := (Threshold.reflected h.free).1.cubic π ε hε
  let q := Insertion.charge ∘ a
  let d := Insertion.color ∘ a
  refine tendsto_nhds_unique (Cartesian.moving h (u := id) tendsto_id q d hy hu)
    ((Cartesian.moving h (u := id) tendsto_id q d hx hl).congr fun b => ?_)
  have hd := integral_map hm.aemeasurable
    (Half.observable_cont ν (2^(v b)) q d (X b)).aestronglyMeasurable
  rw [hm.map_eq] at hd
  exact hd.trans (integral_congr_ae (.of_forall fun σ =>
    (Half.observable_map ν (2^(v b)) q d (X b) T σ).symm))

include h in
theorem quarter (a : Fin k → Tag) (hij : i ≠ j) (hx : Function.Injective x) :
    eval ν f v a (planeConfigRotation i j hij (Real.pi/2) x) = eval ν f v a x := by
  let ε (r : Fin 3) : ℤ := if r = i then -1 else 1
  have hy : Function.Injective (planeConfigRotation i j hij (Real.pi/2) x) :=
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv _
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.planeRotation_orthogonal hij _)).injective.comp hx
  refine cubic h (Equiv.swap i j) ε (by intro b; unfold ε; split <;> simp) a hx _ hy ?_
  intro b r
  simp only [planeConfigRotation,rotationConfigEquiv_apply,planeRotation,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  by_cases hri : r = i
  · subst r
    rw [coordinatePlaneRotation_mulVec_left hij]
    simp [ε]
  by_cases hrj : r = j
  · subst r
    rw [coordinatePlaneRotation_mulVec_right hij]
    simp [ε,hij.symm]
  rw [coordinatePlaneRotation_mulVec_other hri hrj,Equiv.swap_apply_of_ne_of_ne hri hrj]
  simp [ε,hri]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
