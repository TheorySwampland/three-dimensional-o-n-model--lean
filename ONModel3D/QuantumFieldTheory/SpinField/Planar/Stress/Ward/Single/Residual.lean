module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Representation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Unitarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Translation

/-! The residual translation charge is a primary vector below the spin-one
unitarity bound. After it vanishes, covariance recovers the action on
every isolated magnetic slot. The null action is treated as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {n : ℕ} {K₀ : Kernel 2} {x : Config 2 n} {H : ScalarStressKernel 2 (Fin 2)}

namespace Representation

variable (R : Representation H G Δ)

theorem response (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ))
    (hc : H.IsConformal (fun _ => Δ)) (hi : Interior G K₀ Δ)
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (b j : Fin 3) :
    ⟪R.charge hg i b, P H Δ l x j⟫_ℝ =
      if b = j then 2 * Δ * (radialFactor Δ x *
        K₀ (n+1) (Fin.cons i l) (Fin.cons 0 (inversion ∘ x))) else 0 := by
  have hr : ⟪R.charge hg i b, P H Δ l x j⟫_ℝ =
      2 * radialFactor Δ x *
        (WardFlux.rotation G (Fin.cons i l) 0 j b 4 (Fin.cons 0 (inversion ∘ x)) +
          (if b = j then 1 else 0) *
            WardFlux.dilation G (Fin.cons i l) 0 4 (Fin.cons 0 (inversion ∘ x))) := by
    rw [R.special hc hg hp i l hx,
      special_flux (fun t => (hg.physical_regular (Δ := Δ) i l hx t).admissible)]
    simp only [weighted_physical, ← Finset.mul_sum, WardFlux.rotation, WardFlux.dilation]
    ring
  rw [hr, hi.skew i l hx, hi.trace i l hx]
  split <;> ring

theorem charge_zero (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ))
    (hc : H.IsConformal (fun _ => Δ)) (hb : BoundedOrbit H Δ)
    (hi : Interior G (fun _ _ _ => 0) Δ) (hΔ : Δ < 1) (i : Fin 2) (b : Fin 3) :
    R.charge hg i b = 0 := by
  have hw : WeakVector H Δ (1 + Δ) (R.charge hg i) := by
    constructor
    · exact fun _ l _ hx a => R.dilation hc hg hp i l hx a
    · intro m l y hy a j
      rw [R.response hg hp hc hi i l hy]
      simp
    intro m l y hy a j k
    rw [R.rotation hc hg hp i l hy]
    split_ifs <;> simp only [inner_sub_left, inner_zero_left]
  exact hw.zero hc hb (by linarith) b

theorem residual (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ))
    (hc : H.IsConformal (fun _ => Δ))
    (hm : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      H m (.inl ∘ l) z = K₀ m l z)
    (hi : Interior G K₀ Δ) (i : Fin 2) :
    WeakVector H Δ (Δ + 1) (fun b => R.charge hg i b - magneticGradient hc i b) := by
  constructor
  · intro m l y hy b
    rw [inner_sub_left, inner_sub_left, R.dilation hc hg hp i l hy,
      gradient_dilation hc i l hy]
    ring
  · intro m l y hy b j
    rw [inner_sub_left, R.response hg hp hc hi i l hy, gradient_primary hc i l hy b j,
      magnet_zero hm i l hy, sub_self]
  intro m l y hy b j k
  simp only [inner_sub_left, R.rotation hc hg hp i l hy, gradient_rotation hc i l hy]
  split_ifs <;> simp only [inner_sub_left, inner_zero_left] <;> ring

include R

theorem at_center (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ))
    (hc : H.IsConformal (fun _ => Δ))
    (hm : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      H m (.inl ∘ l) z = K₀ m l z)
    (hb : BoundedOrbit H Δ) (hi : Interior G K₀ Δ) (hΔ : Δ < 1)
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    WardFlux.translation G (Fin.cons i l) 0 b 4 (Fin.cons 0 (inversion ∘ x)) =
      fderiv ℝ (fun z => H (n+1) (Fin.cons (.inl i) (.inl ∘ l))
        (Fin.cons z (inversion ∘ x))) 0 (axis b) := by
  have hz := (R.residual hg hp hc hm hi i).zero hc hb (by linarith) b
  have he := congrArg (fun v : Space H Δ => ⟪v, state H Δ l x⟫_ℝ) (sub_eq_zero.mp hz)
  rw [← R.flux_physical hg i l hx b, physical_translation, magneticGradient_inner hc i l b hx] at he
  let f (z : Point 2) := H (n+1) (Fin.cons (.inl i) (.inl ∘ l)) (Fin.cons z (inversion ∘ x))
  have ht : (fun z => magnet H Δ i l z x) = radialFactor Δ x • f := rfl
  rw [ht, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul] at he
  have hr : 0 < radialFactor Δ x := inv_pos.mpr (size_pos Δ hx)
  exact mul_left_cancel₀ hr.ne' he

theorem zero_at_center (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ))
    (hc : H.IsConformal (fun _ => Δ)) (hb : BoundedOrbit H Δ)
    (hi : Interior G (fun _ _ _ => 0) Δ) (hΔ : Δ < 1)
    (i : Fin 2) (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    WardFlux.translation G (Fin.cons i l) 0 b 4 (Fin.cons 0 (inversion ∘ x)) = 0 := by
  have he := R.flux_physical hg i l hx b
  rw [physical_translation, R.charge_zero hg hp hc hb hi hΔ, inner_zero_left] at he
  have hr : 0 < radialFactor Δ x := inv_pos.mpr (size_pos Δ hx)
  exact (mul_eq_zero.mp he).resolve_left hr.ne'

end Representation

end WardFlux.Single

namespace WardFlux.Single

open QFTInfra.CFT RadialBridge
open Critical.Interaction hiding radius
open Insertion.Radial (Good BoundedOrbit)

variable {G H : ScalarStressKernel 2 (Fin 2)} {K₀ : Kernel 2} {Δ : ℝ}
  {n j k : ℕ} {y : Config 2 n} {v : Point 2} {t : ℝ}

def Recentered (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} (l : Fin (n+1) → Fin 2) (i : Fin (n+1)),
    Function.Injective (Fin.cons (y i + x) y) → ∀ A : Tensor,
      singleStress G A l y (y i + x) =
        singleStress G A (Fin.cons (l i) (remove i l)) (Fin.cons 0 (recenter i y)) x

theorem constant_mode (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (y : Config 2 n) (i : Fin n) (b : Fin 3) (k : ℕ) :
    (∑ c, mode G l k y i c (fun _ => axis b c)) = translation G l i b k y := by
  have he (c : Fin 3) : mode G l k y i c (fun _ => axis b c) =
      if c = b then translation G l i b k y else 0 := by
    by_cases hc : c = b
    · subst c
      simp [axis, translation]
    simp [axis, hc, mode]
  simp [he]

theorem Fields.translation_eq (hg : Fields G) (hy : Apart j y) (hjk : j ≤ k)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) :
    translation G l i b j y = translation G l i b k y := by
  have hj := hg.extract l contDiff_const (Killing.constant (axis b)) hy (apart_bell hy i)
  have hk := hg.extract l contDiff_const (Killing.constant (axis b)) (hy.mono hjk)
    (apart_bell hy i)
  rw [constant_mode] at hj hk
  exact hj.symm.trans hk

theorem scale_stress (hp : G.IsPrimary (fun _ => Δ)) (ht : 0 < t)
    (l : Fin n → Fin 2) (hd : Function.Injective (Fin.cons v y)) (A : Tensor) :
    singleStress G A l (t • y) (t • v) =
      t ^ (-(3 + n * Δ)) * singleStress G A l y v := by
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inr A) (.inl ∘ l)
  have he := (hp _ L _ hd).1 1 0 t (by simp) ht
  have hl : ScalarStressKernel.transform 1 ∘ L = L := by
    funext i
    cases i using Fin.cases <;> simp [L, ScalarStressKernel.transform]
  have hsum : (∑ i, ScalarStressKernel.dimension (fun _ => Δ) (L i)) = 3 + n * Δ := by
    simp [L, Fin.sum_univ_succ, ScalarStressKernel.dimension]
    ring
  have hv : (fun i => t • (Fin.cons v y : Config 2 (n + 1)) i) =
      Fin.cons (t • v) (t • y) :=
    Fin.comp_cons (fun x => t • x) v y
  simp only [hl, hsum, Matrix.one_mulVec, add_zero, hv] at he
  exact he

private theorem scale_weight (ht : 0 < t) (r d : ℝ) :
    t * ((t * r) ^ 2 * t ^ (-(3 + d))) = t ^ (-d) * r ^ 2 := by
  have he : t ^ (3 : ℕ) * t ^ (-(3 + d)) = t ^ (-d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    norm_num
  rw [← he]
  ring

theorem density_scale (hp : G.IsPrimary (fun _ => Δ)) (hr : Recentered G) {z : Config 2 (n + 1)}
    (hy : Apart j z) (l : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) (b : Fin 3)
    (u : Point 2) :
    magnify j * RadialBridge.density G (Fin.cons (l i) (remove i l)) 0 b 4 (Fin.cons 0 (exterior j i z)) u =
      magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * RadialBridge.density G l i b (j + 4) z u := by
  rw [RadialBridge.density, RadialBridge.density, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : unitPartial a u = 0
  · simp only [ha, mul_zero]
  let k := j + 4
  have hpartial := gate_scaled k (z i) u a
  have hm : z i + width k • u ∈ tsupport (fderiv ℝ (gate k (z i))) := by
    by_contra h
    simp only [image_eq_zero_of_notMem_tsupport h, zero_apply, mul_zero] at hpartial
    exact ha hpartial.symm
  have hd := (hy.mono (show j ≤ k from Nat.le_add_right _ _)).distinct i hm
  let A : Tensor := Matrix.single a b 1
  let l' := Fin.cons (α := fun _ : Fin (n + 1) => Fin 2) (l i) (remove i l)
  have he := Single.scale_stress hp (magnify_pos j) l' (distinct_center hd) A
  have hx : magnify j • (Fin.cons 0 (recenter i z) : Config 2 (n + 1)) =
      Fin.cons 0 (exterior j i z) := by
    funext m
    cases m using Fin.cases <;> simp [exterior]
  rw [hx, smul_smul, magnify_width, ← hr l i hd A] at he
  rw [Fin.cons_zero, zero_add]
  change magnify j * (width 4 ^ 2 * singleStress G A l' (Fin.cons 0 (exterior j i z))
      (width 4 • u) * unitPartial a u) =
    magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * (width k ^ 2 *
      singleStress G A l z (z i + width k • u) * unitPartial a u)
  rw [he, ← magnify_width j, neg_mul]
  have hc := scale_weight (magnify_pos j) (width k) (((n + 1 : ℕ) : ℝ) * Δ)
  simp only [k, ← mul_assoc] at hc ⊢
  rw [hc]

theorem Fields.translation_scale (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ))
    (hr : Recentered G) {z : Config 2 (n + 1)}
    (hy : Apart j z) (l : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) (b : Fin 3) :
    magnify j * translation G (Fin.cons (l i) (remove i l)) 0 b 4 (Fin.cons 0 (exterior j i z)) =
      magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * translation G l i b j z := by
  rw [hg.translation_eq hy (Nat.le_add_right j 4) l i b, flux_integral, flux_integral,
    mul_neg, mul_neg, ← integral_const_mul, ← integral_const_mul]
  exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall (Single.density_scale hp hr hy l i b)))

theorem Representation.translation (R : Representation H G Δ)
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hr : Recentered G)
    (hc : H.IsConformal (fun _ => Δ))
    (hm : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      H m (.inl ∘ l) z = K₀ m l z)
    (hb : BoundedOrbit H Δ) (hi : Interior G K₀ Δ) (hΔ : Δ < 1) :
    Translation G K₀ := by
  intro m l y j hy i b
  cases m with
  | zero => exact Fin.elim0 i
  | succ r =>
    have he := R.at_center hg hp hc hm hb hi hΔ (l i) (remove i l) (radial_good hy i) b
    rw [undo_exterior] at he
    have hf := hg.translation_scale hp hr hy l i b
    rw [he, derivative_scale hc hm hy.injective] at hf
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos (magnify_pos j) _).ne' hf.symm

theorem Representation.translation_zero (R : Representation H G Δ)
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hr : Recentered G)
    (hc : H.IsConformal (fun _ => Δ)) (hb : BoundedOrbit H Δ)
    (hi : Interior G (fun _ _ _ => 0) Δ) (hΔ : Δ < 1) :
    Translation G (fun _ _ _ => 0) := by
  intro m l y j hy i b
  cases m with
  | zero => exact Fin.elim0 i
  | succ r =>
    have he := R.zero_at_center hg hp hc hb hi hΔ (l i) (remove i l) (radial_good hy i) b
    rw [undo_exterior] at he
    have hf := hg.translation_scale hp hr hy l i b
    rw [he, mul_zero] at hf
    rw [(mul_eq_zero.mp hf.symm).resolve_left (Real.rpow_pos_of_pos (magnify_pos j) _).ne']
    simp

theorem Fields.affine (hg : Fields G) (hq : Translation G K₀) (hl : Leading G K₀ Δ)
    (hu : UnitControl G) (hs : MagneticSmooth K₀) : AffineLimit G K₀ Δ where
  shift n l i b := ShellLimit.of_equal (fun m z hz => hq n l z m hz i b)
    fun z hz => ((hs n l z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  first _ := hg.first hl hu

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
