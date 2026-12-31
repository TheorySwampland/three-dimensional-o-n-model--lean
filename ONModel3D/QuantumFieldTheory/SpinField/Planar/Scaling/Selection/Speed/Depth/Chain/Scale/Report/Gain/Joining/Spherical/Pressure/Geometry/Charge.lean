module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Growth

/-! Count incidences in both directions. A parent meets a full
child neighborhood, while each child sees boundedly many parents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset
open scoped Classical

variable {I E : Type*} [MetricSpace E] {G : Gas I}
    {S : Finset I} {x : I} {z : I → E} {r : ℝ}

variable {J : Type*} {p : I → J} {k M : ℕ}

theorem charge (h : G.Connected S) (hz : ∀ i j, G.clash i j → dist (z i) (z j) ≤ r)
    (U : I → Finset J) (hu : ∀ i, (U i).card ≤ M)
    (hp : ∀ i j, dist (z j) (z i) ≤ (k:ℝ)*r → p i ∈ U j) :
    (S.image p).card * min S.card k ≤ S.card * M := by
  let f (y : J) (j : I) : ℕ := if y ∈ U j then 1 else 0
  have ha (y : J) (hy : y ∈ S.image p) : min S.card k ≤ ∑ j ∈ S, f y j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine (min_le_min_left _ (Nat.le_succ k)).trans ((growth h hz hi k).trans ?_)
    rw [card_eq_sum_ones]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f (p i))
      (show near S z i r k ⊆ S from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    refine sum_le_sum fun j hj => ?_
    unfold f
    rw [ite_eq_left (hp i j (mem_filter.mp hj).2)]
  have hb (j : I) (_ : j ∈ S) : (∑ y ∈ S.image p, f y j) ≤ M := by
    unfold f
    rw [← sum_filter,← card_eq_sum_ones]
    exact (card_le_card fun y hy => (mem_filter.mp hy).2).trans (hu j)
  have ht := sum_le_sum ha
  rw [sum_comm] at ht
  simpa only [sum_const,smul_eq_mul] using ht.trans (sum_le_sum hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
