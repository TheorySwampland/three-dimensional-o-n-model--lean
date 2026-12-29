module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Uniform

/-! For balanced inner lists, an unbalanced exterior gives
zero on both sides of the covariance. Thus the comparison on
balanced exterior words suffices for every inner-neutral word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν K) {t : ℝ}

open Collision.Group.Word (Bound loss)

theorem loss_nonneg (Δ : ℝ) (ht : 0 < t) (k : ℕ) (p n a b : List Slot) :
    0 ≤ loss (h.table Δ t k) p n a b := by
  have hf := h.result Δ ht k
  unfold loss Collision.Removal.mark
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hf.nonneg _ _) (hf.nonneg _ _)

theorem neutral (Δ : ℝ) (ht : 0 < t) (k : ℕ) (p n a b : List Slot)
    (he : p.length = n.length) : Bound (h.table Δ t k) p n a b := by
  by_cases hab : a.length = b.length
  · exact h.bound Δ ht k p n a b hab
  have hf := (h.result Δ ht k).symmetric.neutral
  have hu := hf a b hab
  have hw := hf (p++a) (n++b) (by simp only [List.length_append,he,ne_eq,
    add_right_inj,hab,not_false_eq_true])
  constructor
  · rw [hu,hw,Complex.zero_re,mul_zero,zero_add]
    exact h.loss_nonneg Δ ht k p n a b
  rw [hu,hw,Complex.zero_re,mul_zero,zero_add]
  exact h.loss_nonneg Δ ht k p n b a

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
