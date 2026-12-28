module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone

/-! The exact coefficient relating the normalized shear to the
difference of two orthogonal diameters of equal radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial Matrix
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}

def chordSquare (K : Kernel 2) (h : ℝ) (u v : Point 2) : ℝ :=
  shellPair K h u u + shellPair K h v v - shellPair K h v u - shellPair K h u v

def chordScale (Δ : ℝ) : ℝ := ((2 : ℝ) ^ (2 * Δ - 3) / 2) ^ 2 / 2

theorem chordScale_pos (Δ : ℝ) : 0 < chordScale Δ := by
  unfold chordScale
  positivity

private def signed (Δ h : ℝ) (i : Bool × Fin 2) : ℝ :=
  if i.1 then h ^ (2 * Δ) else -(h ^ (2 * Δ))

private theorem packet_signed (hh : 0 < h) (Δ : ℝ) (i : Bool × Fin 2) :
    packetWeight Δ h i = ((2 : ℝ) ^ (2 * Δ - 3) / 2) / h ^ 3 * signed Δ h i := by
  rw [packetWeight, Real.mul_rpow (by norm_num) hh.le, Real.rpow_sub hh,
    show h ^ (3 : ℝ) = h ^ 3 from Real.rpow_ofNat _ _]
  rcases i with ⟨s, i⟩
  cases s <;> norm_num [direction, signed] <;> ring

private theorem signed_product (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
    Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) (Δ : ℝ) :
    product G Δ (oriented hh h1 u v) (signed Δ h) (oriented hh h1 u v) (signed Δ h) =
      chordSquare K h u.val v.val := by
  rw [chordSquare, ← shell_product hm hh h1 u u Δ, ← shell_product hm hh h1 v v Δ,
    ← shell_product hm hh h1 v u Δ, ← shell_product hm hh h1 u v Δ]
  simp only [product, Fintype.sum_prod_type, Fintype.sum_bool, signed, oriented, Bool.false_eq_true,
    ↓reduceIte, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

theorem chord_square (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) (huv : u.val ⬝ᵥ v.val = 0) :
    shearSquare (K 4) Δ h =
      chordScale Δ * (chordSquare K h u.val v.val / h ^ 6) := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← orthogonal_square hc hm hh h1 u v huv, ← signed_product hm hh h1 u v Δ]
  simp only [product, chordScale, packet_signed hh, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem chord_nonneg (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) :
    0 ≤ chordSquare K h u.val v.val := by
  rw [← signed_product hm hh h1 u v Δ]
  exact pairing_nonneg hc _ _

theorem subpower_of_chord (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (u v : Direction) (huv : u.val ⬝ᵥ v.val = 0) {C : ℝ}
    (hb : ∀ᶠ r in 𝓝[>] 0, chordSquare K r u.val v.val / r ^ 6 ≤ C) :
    Subpower (shearSquare (K 4) Δ) := by
  apply Subpower.of_bound (C := chordScale Δ * C)
  filter_upwards [hb, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)] with r hr h0 h1
  change 0 < r at h0
  rw [Real.norm_eq_abs, chord_square hc hm h0 h1 u v huv, abs_of_nonneg
    (mul_nonneg (chordScale_pos Δ).le (div_nonneg (chord_nonneg hc hm h0 h1 u v) (by positivity)))]
  exact mul_le_mul_of_nonneg_left hr (chordScale_pos Δ).le

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
