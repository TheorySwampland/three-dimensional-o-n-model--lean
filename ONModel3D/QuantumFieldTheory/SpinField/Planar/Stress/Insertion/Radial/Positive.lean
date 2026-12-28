module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! The normalized radial pairing is a positive form. This is ordinary time
reflection positivity in the translated inversion chart. -/

open ScalarStressKernel
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ}

theorem invert_spin (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (hn : ∀ i, x i ≠ 0) :
    spin G n l (inversion ∘ x) = (∏ i, radius (x i) ^ (2 * Δ)) * spin G n l x :=
  (hc.primary n (.inl ∘ l) x hx).2 hn

theorem chart_spin (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (hn : ∀ i, x i + axisTime ≠ 0) :
    spin G n l (chart ∘ x) = (∏ i, radius (x i + axisTime) ^ (2 * Δ)) * spin G n l x := by
  have hi : Function.Injective (fun i => x i + axisTime) :=
    fun _ _ h => hx (add_right_cancel h)
  have he := shift_spin hc l (inv_injective.comp hi) (-((1/2 : ℝ) • axisTime))
  rw [invert_spin hc l hi hn, shift_spin hc l hx] at he
  exact he

/-- The two fixed chart factors attach separately to the two words.
The normalization by the spherical inversion is retained in `pairing`. -/
theorem chart_pairing (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    reflectedPairing G a.positive b.positive =
      a.poleScale Δ * b.poleScale Δ * pairing G Δ a b := by
  have he : reflectedPairing G a.positive b.positive =
      spin G (a.length + b.length) (Fin.append a.label b.label)
        (chart ∘ Fin.append a.outer b.point) := by
    let Q := QFTInfra.CFT.reflection (axis (0 : Axis 2))
    have hp : (fun i => Q.mulVec (a.positive.point i)) = chart ∘ a.outer := by
      funext i
      exact (chart_mirror (a.nonzero i) (a.inside i)).symm
    unfold reflectedPairing
    dsimp only
    rw [hp, map_append, spin, map_append]
    rfl
  rw [he, chart_spin hc _ (a.joint_distinct b) (a.shift_off_pole b), pairing,
    Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, a.poleScale_outer Δ]
  unfold Word.poleScale
  ring

theorem pairing_right (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    pairing G Δ a b = (b.scale Δ)⁻¹ *
      spin G (a.length + b.length) (Fin.append a.label b.label)
        (Fin.append a.point b.outer) := by
  have hi := invert_spin hc (Fin.append a.label b.label) (a.joint_distinct b) (a.joint_ne b)
  have hx : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  rw [map_append, hx, Fin.prod_univ_add] at hi
  simp only [Fin.append_left, Fin.append_right, a.scale_outer Δ] at hi
  rw [show inversion ∘ b.point = b.outer from rfl] at hi
  rw [pairing, hi]
  have hb := (b.scale_pos Δ).ne'
  unfold Word.scale at hb ⊢
  field_simp

theorem pairing_symm (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    pairing G Δ a b = pairing G Δ b a := by
  have he := Conservation.pairing_comm hc.permutation hc.primary a.positive b.positive
  rw [chart_pairing hc, chart_pairing hc, mul_comm (b.poleScale Δ)] at he
  exact mul_left_cancel₀ (mul_ne_zero (a.poleScale_pos Δ).ne' (b.poleScale_pos Δ).ne') he

/-- The original reflection positivity holds for any finite index type and
the two chart factors cancel in the coefficients. -/
theorem pairing_nonneg (hc : G.IsConformal (fun _ => Δ))
    {ι : Type} [Fintype ι] (a : ι → Word) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * pairing G Δ (a i) (a j) := by
  have hp := Conservation.gram hc.positive (fun i => (a i).positive)
    (fun i => c i / (a i).poleScale Δ)
  refine hp.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [chart_pairing hc]
  have hi := ((a i).poleScale_pos Δ).ne'
  have hj := ((a j).poleScale_pos Δ).ne'
  field_simp

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
