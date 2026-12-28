module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Weight

/-! Simultaneous action of the weighted ball automorphism on radial
magnetic point words preserves their inner products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

theorem shift_spin (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < stretch t)
    (hx : Function.Injective x) (hn : ∀ k, x k ≠ 0) (hd : ∀ k, 0 < den j t (x k))
    (l : Fin n → Fin 2) :
    jac Δ j t x * spin G n l (shift j t ∘ x) = spin G n l x := by
  have hs : spin G n l (move j t ∘ x) = (∏ k, den j t (x k) ^ Δ) * spin G n l x :=
    WardFlux.Chart.primary hc (.inl ∘ l) hx hd
  have hm : Function.Injective (move j t ∘ x) := by
    intro a b h
    apply hx
    exact shift_inj ht j (hn a) (hn b) (by simp only [shift, Function.comp_apply] at h ⊢; rw [h])
  have h := (conformal_spin hc n l _ hm).1 1 (-(t • axis j)) (stretch t) (by simp) ht
  have hp : (fun k => stretch t • (1 : Tensor).mulVec ((move j t ∘ x) k) + -(t • axis j)) =
      shift j t ∘ x := by
    funext k
    simp [shift, sub_eq_add_neg]
  rw [hp, hs, neg_mul, Real.rpow_neg ht.le, ← energy_eq Δ n ht] at h
  rw [h]
  have he := jac_cancel ht hd Δ
  have hpos := (energy_pos Δ n ht).ne'
  field_simp
  rw [← he]

theorem shifted_points (ht : 0 < stretch t) (hx : Good x) (ha : Avoids j t x)
    (y : Config 2 m) :
    shift j t ∘ Fin.append (inversion ∘ x) y =
      Fin.append (inversion ∘ (shift j t ∘ x)) (shift j t ∘ y) := by
  rw [map_append]
  have hq : shift j t ∘ (inversion ∘ x) = inversion ∘ (shift j t ∘ x) :=
    funext fun k => (shift_inversion (hx.2.1 k) (den_pos ht (hx.2.2 k) j) (ha k)).symm
  rw [hq]

def image (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (j : Fin 3) (t : ℝ)
    (l : Fin n → Fin 2) (x : Config 2 n) : Space G Δ :=
  jac Δ j t x • state G Δ l (shift j t ∘ x)

theorem inner_image (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < stretch t)
    (hx : Good x) (ha : Avoids j t x) (hy : Good y) (hb : Avoids j t y)
    (l : Fin n → Fin 2) (r : Fin m → Fin 2) :
    ⟪image G Δ j t l x, image G Δ j t r y⟫ = ⟪state G Δ l x, state G Δ r y⟫ := by
  have h₁ := shift_good ht hx ha
  have h₂ := shift_good ht hy hb
  let p : Config 2 (n + m) := Fin.append (inversion ∘ x) y
  have hd : ∀ k, 0 < den j t (p k) := by
    intro k
    cases k using Fin.addCases with
    | left k => simpa only [p, Fin.append_left, Function.comp_apply] using den_outer (hx.2.1 k) (ha k)
    | right k => simpa only [p, Fin.append_right] using den_pos ht (hy.2.2 k) j
  have h := shift_spin hc ht ((hx.word l).joint_distinct (hy.word r))
    (hx.word l |>.joint_ne (hy.word r)) hd (Fin.append l r)
  change jac Δ j t (Fin.append (inversion ∘ x) y) *
    spin G _ (Fin.append l r) (shift j t ∘ Fin.append (inversion ∘ x) y) =
    spin G _ (Fin.append l r) (Fin.append (inversion ∘ x) y) at h
  rw [jac_append, shifted_points ht hx ha] at h
  rw [image, image, real_inner_smul_left, real_inner_smul_right, inner_state hc l h₁ r h₂,
    inner_state hc l hx r hy]
  change jac Δ j t x * (jac Δ j t y * ((size Δ (shift j t ∘ x))⁻¹ *
    spin G _ (Fin.append l r) (Fin.append (inversion ∘ (shift j t ∘ x)) (shift j t ∘ y)))) =
    (size Δ x)⁻¹ * spin G _ (Fin.append l r) (Fin.append (inversion ∘ x) y)
  rw [← h]
  have h₃ := (size_pos Δ hx).ne'
  have h₄ := (size_pos Δ h₁).ne'
  have h₅ := jac_outer ht hx ha Δ
  field_simp
  linear_combination jac Δ j t y * spin G _ (Fin.append l r)
    (Fin.append (inversion ∘ (shift j t ∘ x)) (shift j t ∘ y)) * (-h₅)

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
