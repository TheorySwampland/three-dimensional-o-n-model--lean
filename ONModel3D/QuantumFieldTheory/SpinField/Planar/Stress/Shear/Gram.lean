module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
import Mathlib.Algebra.QuadraticDiscriminant

/-! The shear square is the norm of a two-color packet in a time
reflection chart, with a factor 1/2 from the unit polarization. This
identity is at finite width and uses no assumption of point splitting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry ScalarStressKernel Insertion.Radial
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ h : ℝ}

/-- Test a packet of scalar words against a positive-time word that
may include arbitrary tensor slots. The chart factors are removed
from both sides of the quadratic form. -/
theorem chart_cauchy (hc : G.IsConformal (fun _ => Δ)) {ι : Type} [Fintype ι]
    (a : ι → Word) (c : ι → ℝ) (w : PositiveWord 2 (Fin 2)) :
    (∑ i, c i / (a i).poleScale Δ * reflectedPairing G w (a i).positive) ^ 2 ≤
      reflectedPairing G w w * product G Δ a c a c := by
  let d (i : ι) := c i / (a i).poleScale Δ
  have he (i j : ι) : d i * d j * reflectedPairing G (a i).positive (a j).positive =
      c i * c j * pairing G Δ (a i) (a j) := by
    rw [chart_pairing hc]
    have hi := ((a i).poleScale_pos Δ).ne'
    have hj := ((a j).poleScale_pos Δ).ne'
    unfold d
    field_simp
  have hq (t : ℝ) : 0 ≤ reflectedPairing G w w * (t * t) +
      2 * (∑ i, d i * reflectedPairing G w (a i).positive) * t + product G Δ a c a c := by
    have hp := Conservation.gram hc.positive
      (fun i : Option ι => i.elim w (fun j => (a j).positive)) (fun i => i.elim t d)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_add_distrib, he,
      Conservation.pairing_comm hc.permutation hc.primary (a _).positive w, mul_comm _ t,
      mul_assoc t, ← Finset.mul_sum] at hp
    unfold product
    linarith only [hp]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  unfold d at hd
  linarith only [hd]

/-- One antipodal pair for each direction and color. -/
def packet (hh : 0 < h) (h1 : h < 1) (i : Bool × Fin 2) : Word := face hh h1 (2, i)

def packetWeight (Δ h : ℝ) (i : Bool × Fin 2) : ℝ :=
  (2 * h) ^ (2 * Δ - 3) / 2 * (direction i.1 : ℝ)

theorem packet_point (hh : 0 < h) (h1 : h < 1) (s : Bool) (i : Fin 2) :
    (packet hh h1 (s, i)).point = ![h • unitDiagonal s, -(h • unitDiagonal s)] := by
  simp only [packet, face, dir, faceDirection_two]

theorem packet_outer (hh : 0 < h) (h1 : h < 1) (s : Bool) (i : Fin 2) :
    (packet hh h1 (s, i)).outer = ![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s)] := by
  simpa only [dir, faceDirection_two] using! face_outer hh h1 (2, s, i)

theorem packet_pairing (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (s t : Bool) (i j : Fin 2) (Δ : ℝ) :
    pairing G Δ (packet hh h1 (s, i)) (packet hh h1 (t, j)) =
      (h ^ (-2 * Δ)) ^ 2 * P ![i, i, j, j] ![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
        h • unitDiagonal t, -(h • unitDiagonal t)] := by
  have hd := (packet hh h1 (s, i)).joint_distinct (packet hh h1 (t, j))
  rw [packet_outer, packet_point] at hd
  have ha {α : Type} (a b c d : α) : Fin.append ![a, b] ![c, d] = ![a, b, c, d] := by
    funext k
    fin_cases k <;> rfl
  erw [ha] at hd
  rw [pairing, packet_outer, packet_point]
  erw [ha]
  have hs : (packet hh h1 (s, i)).scale Δ = h ^ (2 * Δ) * h ^ (2 * Δ) :=
    face_scale hh h1 _ _
  rw [hs, neg_mul, Real.rpow_neg hh.le, pow_two, mul_inv]
  congr 1
  change G 4 (.inl ∘ ![i, i, j, j]) _ = _
  erw [ha]
  exact hm _ _ hd

theorem packet_square (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (Δ : ℝ) :
    product G Δ (packet hh h1) (packetWeight Δ h) (packet hh h1) (packetWeight Δ h) =
      2 * shearSquare P Δ h := by
  simp only [product, Fintype.sum_prod_type, packet_pairing hm, packetWeight, shearSquare,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
