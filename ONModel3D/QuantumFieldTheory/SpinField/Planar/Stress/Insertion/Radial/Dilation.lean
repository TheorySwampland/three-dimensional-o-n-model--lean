module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Commutator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Norm

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Moving a radial dilation across the scalar product. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ} {n : ℕ}
    {x y : Config 2 n}

theorem Good.shrink (hx : Good x) (ht : 0 < t) (ht' : t ≤ 1) : Good (t • x) := by
  refine ⟨fun _ _ he => hx.1 (smul_right_injective _ ht.ne' he),
    fun k => smul_ne_zero ht.ne' (hx.2.1 k), fun k => ?_⟩
  rw [Pi.smul_apply, radius_smul ht.le]
  exact (mul_le_of_le_one_left (radius_pos (hx.2.1 k)).le ht').trans_lt (hx.2.2 k)

theorem inv_scale (ht : 0 < t) (p : Point 2) :
    inversion (t • p) = t⁻¹ • inversion p := by
  rw [inversion, inversion, radius_smul ht.le, smul_smul, smul_smul]
  congr 1
  rw [mul_pow, mul_inv]
  field_simp

def size (Δ : ℝ) (x : Config 2 n) : ℝ := ∏ k, radius (x k) ^ (2*Δ)

theorem size_pos (Δ : ℝ) (hx : Good x) : 0 < size Δ x :=
  Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (radius_pos (hx.2.1 k)) _

def energy (Δ : ℝ) (n : ℕ) (t : ℝ) : ℝ := (t ^ Δ) ^ n

theorem energy_pos (Δ : ℝ) (n : ℕ) (ht : 0 < t) : 0 < energy Δ n t :=
  pow_pos (Real.rpow_pos_of_pos ht _) _

theorem energy_mul (Δ : ℝ) (n : ℕ) (ht : 0 < t) (hs : 0 < s) :
    energy Δ n (t*s) = energy Δ n t * energy Δ n s := by
  rw [energy, Real.mul_rpow ht.le hs.le, mul_pow]
  rfl

@[simp] theorem energy_one (Δ : ℝ) (n : ℕ) : energy Δ n 1 = 1 := by simp [energy]

theorem energy_eq (Δ : ℝ) (n : ℕ) (ht : 0 < t) : energy Δ n t = t ^ ((n:ℝ)*Δ) := by
  rw [energy, ← Real.rpow_mul_natCast ht.le, mul_comm]

theorem size_scale (Δ : ℝ) (ht : 0 < t) (x : Config 2 n) :
    size Δ (t • x) = energy Δ n t ^ 2 * size Δ x := by
  have he : t ^ (2*Δ) = (t ^ Δ)^2 := by rw [two_mul, Real.rpow_add ht, sq]
  have hr (p : Point 2) : 0 ≤ radius p := Real.sqrt_nonneg _
  unfold size energy
  simp only [Pi.smul_apply, radius_smul ht.le, Real.mul_rpow ht.le (hr _),
    he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm, pow_mul]

theorem inner_raw (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (hx : Good x)
    (r : Fin n → Fin 2) (hy : Good y) :
    ⟪state G Δ l x, state G Δ r y⟫_ℝ = (size Δ x)⁻¹ *
      spin G (n+n) (Fin.append l r) (Fin.append (inversion ∘ x) y) :=
  inner_state hc l hx r hy

theorem inner_shrink (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (hx : Good x)
    (r : Fin n → Fin 2) (hy : Good y) (ht : 0 < t) (ht' : t ≤ 1) :
    ⟪state G Δ l (t • x), state G Δ r y⟫_ℝ =
      ⟪state G Δ l x, state G Δ r (t • y)⟫_ℝ := by
  have hxt := hx.shrink ht ht'
  have he : Function.Injective (Fin.append (inversion ∘ (t • x)) y) :=
    (hxt.word l).joint_distinct (hy.word r)
  have hd := dilate_spin hc (Fin.append l r) he 0 ht
  have hp : (fun i => t • (1:Tensor).mulVec (Fin.append (inversion ∘ (t • x)) y i) + 0) =
      Fin.append (inversion ∘ x) (t • y) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [inv_scale ht, smul_inv_smul₀ ht.ne']
    | right i => simp only [Fin.append_right, Matrix.one_mulVec, add_zero, Pi.smul_apply]
  have ha : t ^ (-((n+n:ℕ):ℝ) * Δ) = (energy Δ n t ^ 2)⁻¹ := by
    rw [energy_eq Δ n ht, sq, ← Real.rpow_add ht, ← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  rw [hp, ha] at hd
  rw [inner_raw hc l hxt r hy, inner_raw hc l hx r (hy.shrink ht ht'), hd, size_scale Δ ht,
    mul_inv]
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
