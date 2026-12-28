module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Wick
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Orbit

/-! The scalar two-diameter Gram kernel and its vacuum subtraction.
Each diameter carries the factor r^(2Δ), canceling the radial
reflection factor when both have the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial Matrix
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}

/-- Equal-radius Gram kernel of the two-component sum of diameters. -/
def shellPair (K : Kernel 2) (h : ℝ) (u v : Point 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    K 4 ![i, i, j, j] ![h⁻¹ • u, -(h⁻¹ • u), h • v, -(h • v)]

def shellMean (Δ : ℝ) : ℝ := 2 * (2 : ℝ) ^ (-2 * Δ)

def shellExcess (K : Kernel 2) (Δ h : ℝ) (u : Point 2) : ℝ :=
  shellPair K h u u - shellMean Δ ^ 2

theorem direction_ne (u : Direction) : u.val ≠ 0 := fun he =>
  one_ne_zero (u.property.symm.trans (by simp [he, radius]))

theorem shell_distinct (hh : 0 < h) (h1 : h < 1) (u v : Direction) :
    Function.Injective ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)] := by
  have hi := inv_pos.mpr hh
  apply distinct (smul_ne_zero hi.ne' (direction_ne u)) (smul_ne_zero hh.ne' (direction_ne v))
  rw [radius_smul hi.le, radius_smul hh.le, u.property, v.property, mul_one, mul_one]
  exact (h1.trans ((one_lt_inv₀ hh).mpr h1)).ne'

theorem scaled_pairing (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) (i j : Fin 2) :
    h ^ (2 * Δ) * h ^ (2 * Δ) * pairing G Δ (diameter hh h1 u i) (diameter hh h1 v j) =
      K 4 ![i, i, j, j] ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)] := by
  rw [magnet_diameter, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact hm _ _ (shell_distinct hh h1 u v)

theorem shell_product (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) (Δ : ℝ) :
    product G Δ (diameter hh h1 u) (fun _ => h ^ (2 * Δ))
        (diameter hh h1 v) (fun _ => h ^ (2 * Δ)) =
      shellPair K h u.val v.val := by
  simp only [product, scaled_pairing hm, shellPair]

abbrev emptyWord : Word where
  length := 0
  label := Fin.elim0
  point := Fin.elim0
  distinct := Function.injective_of_subsingleton _
  nonzero := fun i => Fin.elim0 i
  inside := fun i => Fin.elim0 i

theorem pairing_empty (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (a : Word) (Δ : ℝ) :
    pairing G Δ emptyWord a = K a.length a.label a.point := by
  have he : emptyWord.scale Δ = 1 := Finset.prod_of_isEmpty _
  rw [pairing, he, inv_one, one_mul, spin, hm _ _ _ (emptyWord.joint_distinct a)]
  change K (0 + a.length) (Fin.append Fin.elim0 a.label) (Fin.append emptyWord.outer a.point) = _
  erw [Fin.append_left_nil _ _ rfl, Fin.append_left_nil _ _ rfl]
  exact (show ∀ (n : ℕ) (h : n = a.length),
      K n (a.label ∘ Fin.cast h) (a.point ∘ Fin.cast h) = K a.length a.label a.point from
    fun n h => by subst n; rfl) _ _

theorem shell_response (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hu : UnitTwoPoint K Δ) (hh : 0 < h) (h1 : h < 1) (u : Direction) :
    response G Δ (diameter hh h1 u) (fun _ => h ^ (2 * Δ)) emptyWord = shellMean Δ := by
  have he (i : Fin 2) :
      h ^ (2 * Δ) * pairing G Δ (diameter hh h1 u i) emptyWord = (2 : ℝ) ^ (-2 * Δ) := by
    rw [pairing_symm hc, pairing_empty hm]
    change h ^ (2 * Δ) * K 2 ![i, i] ![h • u.val, -(h • u.val)] = _
    have hn : h • u.val ≠ -(h • u.val) := fun e =>
      smul_ne_zero hh.ne' (direction_ne u) (neg_eq_self.mp e.symm)
    erw [hu i i _ _ hn, ite_eq_left (Eq.refl i), interaction_radius, radius_antipodal, radius_smul hh.le,
      u.property, mul_one, Real.mul_rpow (by norm_num) hh.le,
      mul_left_comm, ← Real.rpow_add hh]
    ring_nf
    simp
  rw [response, Fin.sum_univ_two, he, he, shellMean, ← two_mul]

theorem shell_nonneg (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ)
    (hh : 0 < h) (h1 : h < 1) (u : Direction) :
    0 ≤ shellExcess K Δ h u.val := by
  have hp := response_sq_le hc (diameter hh h1 u) (fun _ => h ^ (2 * Δ)) emptyWord
  rw [shell_response hc hm hu, shell_product (hm 4), pairing_empty hm, show
    K emptyWord.length emptyWord.label emptyWord.point = 1 from h0, mul_one] at hp
  exact sub_nonneg.mpr hp

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
