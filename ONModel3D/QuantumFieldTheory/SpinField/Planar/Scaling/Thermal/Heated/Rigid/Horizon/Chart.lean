module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Pole

/-! Exact weights of the plane chart on two words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}


namespace Plane

open Compressed (act inverseShift)

variable {G : ScalarStressKernel 2 (Fin 2)} {n m : ℕ}

private theorem spin_send (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (hy : ∀ i, image 4 (x i) ≠ 0) :
    spin G n l (send ∘ x) =
      (energy Δ n (1/8))⁻¹ * (size Δ (offset ∘ x) * size Δ x) * spin G n l x := by
  have ho : Function.Injective (offset ∘ x) :=
    fun _ _ he => hx (inv_injective (sub_left_inj.mp he))
  have h₁ := dilate_spin hc l (Insertion.Radial.inv_injective.comp ho) 0 (by norm_num : (0:ℝ) < 1/8)
  have h₂ : spin G n l (offset ∘ x) = spin G n l (inversion ∘ x) :=
    shift_spin hc l (Insertion.Radial.inv_injective.comp hx) (-tip)
  have h₃ : (1/8:ℝ)^(-(n:ℝ)*Δ) = (energy Δ n (1/8))⁻¹ := by
    rw [energy_eq Δ n (by norm_num : (0:ℝ) < 1/8),neg_mul,Real.rpow_neg (by norm_num)]
  rw [h₃,invert_spin hc l ho (fun i => offset_ne (hn i) (hy i)),h₂,
    invert_spin hc l hx hn] at h₁
  simp only [Matrix.one_mulVec,add_zero] at h₁
  exact h₁.trans (by unfold size; ring)

private theorem size_append (Δ : ℝ) (x : Config 2 n) (y : Config 2 m) :
    size Δ (Fin.append x y) = size Δ x * size Δ y := by
  simp only [size,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

private theorem size_left (Δ : ℝ) (a : Word) :
    size Δ (offset ∘ a.point) = (size Δ (inverseShift a tip))⁻¹ := by
  rw [size,size,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := offset_ne (a.nonzero i) (image_ne (a.inside i))
  change radius (offset (a.point i)) ^ (2*Δ) =
    (radius (inversion (offset (a.point i))) ^ (2*Δ))⁻¹
  rw [inv_radius he,Real.inv_rpow (radius_pos he).le,inv_inv]

private theorem size_right (Δ : ℝ) (b : Word) :
    size Δ (offset ∘ image 4 ∘ b.point) * size Δ (image 4 ∘ b.point) =
      energy Δ b.length (1/8)^2 * b.scale Δ := by
  change _ = _ * size Δ b.point
  rw [← size_scale Δ (by norm_num : (0:ℝ) < 1/8),size,size,size,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he := image_ne (b.inside i)
  simp only [Function.comp_apply,Pi.smul_apply,radius_smul (by norm_num : (0:ℝ) ≤ 1/8)]
  rw [← Real.mul_rpow (show 0 ≤ radius _ from Real.sqrt_nonneg _) (radius_pos he).le,
    offset_radius he,image_twice]
  congr 1
  have hp := (radius_pos he).ne'
  field_simp

theorem chart_pair (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    ⟪act G Δ a (1/8,tip),act G Δ b (1/8,tip)⟫_ℝ =
      spin G _ (Fin.append a.label b.label) (Fin.append a.point (image 4 ∘ b.point)) := by
  let z := Fin.append a.point (image 4 ∘ b.point)
  have hn (i) : z i ≠ 0 := by
    cases i using Fin.addCases with
    | left i => simp only [z,Fin.append_left]; exact a.nonzero i
    | right i => simp only [z,Fin.append_right]; exact image_ne (b.inside i)
  have hy (i) : image 4 (z i) ≠ 0 := by
    cases i using Fin.addCases with
    | left i => simp only [z,Fin.append_left]; exact image_ne (a.inside i)
    | right i => simp only [z,Fin.append_right,Function.comp_apply,image_twice]; exact b.nonzero i
  have he := spin_send hc (Fin.append a.label b.label)
    (separated (by norm_num : (2:ℝ) ≤ 4) a b) hn hy
  have hf : send ∘ image 4 ∘ b.point = inversion ∘ send ∘ b.point := by
    funext i
    exact send_image (b.nonzero i) (image_ne (b.inside i))
  rw [map_append,hf,map_append,size_append,size_append,size_left,
    show energy Δ (a.length+b.length) (1/8) =
      energy Δ a.length (1/8) * energy Δ b.length (1/8) from pow_add _ _ _] at he
  let u := (1/8:ℝ)
  have hu : 0 < u := by unfold u; norm_num
  have hl : size Δ (send ∘ b.point) = energy Δ b.length u ^ 2 * size Δ (inverseShift b tip) :=
    size_scale Δ hu _
  have hp := size_pos Δ (good b)
  rw [hl] at hp
  have hm := (pos_of_mul_pos_right hp (sq_nonneg _)).ne'
  have ha := size_pos Δ (good a)
  rw [show size Δ (send ∘ a.point) = energy Δ a.length u ^ 2 * size Δ (inverseShift a tip)
    from size_scale Δ hu _] at ha
  have hq := (pos_of_mul_pos_right ha (sq_nonneg _)).ne'
  rw [mul_mul_mul_comm (size Δ (inverseShift a tip))⁻¹, size_right Δ b] at he
  simp only [act,real_inner_smul_left,real_inner_smul_right]
  change _ * (_ * ⟪state G Δ a.label (send ∘ a.point),state G Δ b.label (send ∘ b.point)⟫_ℝ) = _
  rw [inner_state hc _ (good a) _ (good b),pairing_right hc]
  change _ * (_ * ((size Δ (send ∘ b.point))⁻¹ * spin G _ (Fin.append a.label b.label)
    (Fin.append (send ∘ a.point) (inversion ∘ send ∘ b.point)))) = _
  rw [hl,he]
  have h₁ := (a.scale_pos Δ).ne'
  have h₂ := (b.scale_pos Δ).ne'
  have h₃ := (energy_pos Δ a.length hu).ne'
  have h₄ := (energy_pos Δ b.length hu).ne'
  simp only [Compressed.weight,show size Δ a.point = a.scale Δ from rfl]
  unfold u at *
  field_simp

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
