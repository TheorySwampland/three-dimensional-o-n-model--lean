module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ordinary.Open

/-! # Norm of an open path with separated insertions at each cut -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Mark

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Angular (periodNeighbourhood)
open Light.Slab.Angular.Mark (norm_ofFn_prod_le)
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {β : Length.Band} {n : ℕ} {b d : ℕ+} {I J : Type*}

/-- The matrix for one step, after inserting all readings at that cut. -/
def edge (S : Finset I) (M : I → Mark β n b d) (p : I → J) (j : J) :
    Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ :=
  fun u v => Strip.Flat.layer β n b d u v * ∏ i ∈ S with p i = j, (M i).read u v

theorem edge_empty (S : Finset I) (M : I → Mark β n b d) (p : I → J) (j : J)
    (hj : ∀ i ∈ S, p i ≠ j) : edge S M p j = Strip.Flat.layer β n b d := by
  have he : S.filter (fun i => p i = j) = ∅ := Finset.filter_eq_empty_iff.mpr hj
  ext u v
  simp [edge, he]

theorem edge_norm (S : Finset I) (M : I → Mark β n b d) (p : I → J) (j : J)
    (hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → p i = p k →
      Disjoint (M i).support (periodNeighbourhood (M k).support)) :
    ‖edge S M p j‖ ≤ ‖Strip.Flat.layer β n b d‖ := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := finite_factor (S.filter fun i => p i = j) M (by
    intro i hi k hk hik
    obtain ⟨hi, hip⟩ := Finset.mem_filter.mp hi
    obtain ⟨hk, hkp⟩ := Finset.mem_filter.mp hk
    exact hsep i hi k hk hik (hip.trans hkp.symm))
  have hm : edge S M p j = X * Strip.Flat.layer β n b d * Y := by
    ext u v
    exact hXY u v
  rw [hm]
  calc
    _ ≤ (‖X‖ * ‖Strip.Flat.layer β n b d‖) * ‖Y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg Y))
    _ ≤ ‖Strip.Flat.layer β n b d‖ := by
      simpa only [one_mul, mul_one] using
        mul_le_mul (mul_le_mul_of_nonneg_right hX (norm_nonneg (Strip.Flat.layer β n b d)))
          hY (norm_nonneg Y) (mul_nonneg zero_le_one (norm_nonneg (Strip.Flat.layer β n b d)))

/-- Regroup the readings by their cut, leaving the original kernel at each step. -/
theorem prod_read_edge [Fintype J] (S : Finset I) (M : I → Mark β n b d) (p : I → J)
    (u v : J → Flat.Layer n b d) :
    (∏ i ∈ S, (M i).read (u (p i)) (v (p i))) =
      ∏ j, edge S M p j (u j) (v j) / Strip.Flat.layer β n b d (u j) (v j) := by
  rw [← Finset.prod_fiberwise S p (fun i => (M i).read (u (p i)) (v (p i)))]
  apply Finset.prod_congr rfl
  intro j _
  rw [edge, mul_div_cancel_left₀ _ ((Strip.Cycle.layer_ne_zero β n b d) (u j) (v j))]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- The path with any number of separated insertions at each cut has norm at most
the corresponding power of the unmarked transfer norm. -/
theorem open_bound (S : Finset I) (M : I → Mark β n b d) (h : ℕ) (p : I → Fin h)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i = p j →
      Disjoint (M i).support (periodNeighbourhood (M j).support)) :
    ‖Chess.openPath (Strip.Flat.layer β n b d) h
      (fun x => ∏ i ∈ S, (M i).read (x (p i).castSucc) (x (p i).succ))‖ ≤
      ‖Strip.Flat.layer β n b d‖^h := by
  rw [Chess.openPath_ratio (Strip.Flat.layer β n b d) h _ (edge S M p) (Strip.Cycle.layer_ne_zero β n b d)
    (fun x => prod_read_edge S M p (fun j => x j.castSucc) (fun j => x j.succ))]
  exact norm_ofFn_prod_le (edge S M p) _ (fun j => edge_norm S M p j hsep)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Mark
end
