module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Profile

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! The exterior magnetic word is moved inside the unit ball by inversion.
Its squared radial norm is a continuous function at distinct exterior
points. The same norm bounds every sufficiently narrow stress packet. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ h : ℝ} {n : ℕ}
  {y : Config 2 n}

theorem exterior_ne (hd : ∀ i, 1 < radius (y i)) (i : Fin n) : y i ≠ 0 := by
  intro he
  have h := hd i
  norm_num [he, radius] at h

def external (l : Fin n → Fin 2) (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    Word where
  length := n
  label := l
  point := inversion ∘ y
  distinct := inv_injective.comp hy
  nonzero i := inv_ne (exterior_ne hd i)
  inside i := by
    rw [Function.comp_apply, inv_radius (exterior_ne hd i)]
    exact inv_lt_one_of_one_lt₀ (hd i)

theorem external_outer (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    (external l hy hd).outer = y := funext fun i => inv_twice (y i)

theorem external_distinct (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    Function.Injective (Fin.append y (inversion ∘ y)) := by
  let a := external (fun _ => 0) hy hd
  have h := a.joint_distinct a
  rw [external_outer] at h
  exact h

/-- Squared radial norm of a spectator word outside the unit sphere. -/
def majorant (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (y : Config 2 n) : ℝ :=
  (∏ i, radius (inversion (y i)) ^ (2 * Δ)) *
    spin G (n+n) (Fin.append l l) (Fin.append y (inversion ∘ y))

theorem majorant_eq (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    majorant G Δ l y =
      (external l hy hd).scale Δ ^ 2 * pairing G Δ (external l hy hd) (external l hy hd) := by
  rw [pairing, external_outer, sq, mul_assoc, mul_inv_cancel_left₀
    ((external l hy hd).scale_pos Δ).ne']
  rfl

theorem continuousOn_majorant (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {L : Set (Config 2 n)}
    (hi : ∀ y ∈ L, Function.Injective y) (hd : ∀ y ∈ L, ∀ i, 1 < radius (y i)) :
    ContinuousOn (majorant G Δ l) L := by
  have hv (i : Fin n) : ContinuousOn (fun y : Config 2 n => inversion (y i)) L :=
    fun y hy => ((inv_continuousAt (exterior_ne (hd y hy) i)).comp (f := fun v : Config 2 n => v i)
      (continuous_apply i).continuousAt).continuousWithinAt
  have hp : ContinuousOn (fun y : Config 2 n => Fin.append y (inversion ∘ y)) L := by
    apply continuousOn_pi.mpr
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using
        (continuous_apply i).continuousOn (s := L)
    | right i => simpa only [Fin.append_right, Function.comp_apply] using hv i
  refine ContinuousOn.mul (continuousOn_finsetProd _ fun i _ => ?_) ?_
  · exact (continuous_radius.comp_continuousOn (hv i)).rpow_const fun y hy =>
      Or.inl (radius_pos (inv_ne (exterior_ne (hd y hy) i))).ne'
  · exact (hc.smooth (n+n) (.inl ∘ Fin.append l l)).continuousOn.comp hp fun y hy =>
      external_distinct (hi y hy) (hd y hy)

theorem move_response (hc : G.IsConformal (fun _ => Δ)) (hh : 0 < h) (hh' : h < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    splitStress G Δ B h A 0 (.inl ∘ l) y =
      (external l hy hd).scale Δ *
        response G Δ (face hh hh') (coefficient Δ B h A) (external l hy hd) := by
  rw [response_face hc, mul_inv_cancel_left₀ ((external l hy hd).scale_pos Δ).ne',
    external_outer]
  rfl

/-- The square is bounded by an ordinary magnetic kernel on a reflected
word and a single four-point profile at half-width `h²`. -/
theorem split_sq_le (hc : G.IsConformal (fun _ => Δ)) (hh : 0 < h) (hh' : h < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    splitStress G Δ B h A 0 (.inl ∘ l) y ^ 2 ≤
      profile G Δ B A A (h ^ 2) * majorant G Δ l y := by
  rw [move_response hc hh hh' A B l hy hd, mul_pow, majorant_eq G Δ l hy hd, mul_left_comm,
    pow_two h, ← product_face hc hh hh' hh hh' A A B]
  exact mul_le_mul_of_nonneg_left (response_sq_le hc _ _ _) (sq_nonneg _)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
