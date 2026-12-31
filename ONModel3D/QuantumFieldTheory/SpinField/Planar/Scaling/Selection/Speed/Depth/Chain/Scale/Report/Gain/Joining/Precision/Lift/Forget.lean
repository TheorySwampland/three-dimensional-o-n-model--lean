module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Scatter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Combine

/-! Forgetting the output letters removes every term with a
free correction. Hence the original unmarked packet coefficient
survives, including when the packet is a singleton. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Acceleration.Register (Geometry Packet title output title_singleton singleton_connected reads)
open Translation.Packet (packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {x y : Site} {A M X : Finset Site}
    {D S V : Finset (Finset Site)}

open Activity

theorem vacant_refl (m : ℕ) (M : Finset Site) (D : Finset (Finset Site)) :
    Vacant m M D D := by
  simp [Vacant,output]

theorem Vacant.nonempty (h : Vacant m M V D) (hne : V ≠ D) :
    (output m (D \ V)).Nonempty := by
  by_contra! he
  have hv := h.recover
  rw [show output m (D \ V) = ∅ by simpa using he] at hv
  exact hne (by simpa [supplement] using hv)

variable {Y G : Type} [Fintype Y] [NormedAddCommGroup G]
    (f : Finset (Finset Site) → Finset Site → Y → G)

theorem scatter_sum
    (hc : ∀ V, Vacant m M V D → ∀ A : Finset Site,
      A.Nonempty → A = output m (D \ V) → ∑ i, f V A i = 0) :
    ∑ i, scatter m M f D i = ∑ i, f D ∅ i := by
  simp only [scatter,Finset.sum_apply]
  have hD : D ∈ D.powerset.filter (fun V => Vacant m M V D) :=
    mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),vacant_refl _ _ _⟩
  rw [sum_comm,sum_eq_single_of_mem D hD]
  · simp [output]
  intro V hv hne
  have he := (mem_filter.mp hv).2
  exact hc V he _ (he.nonempty hne) rfl

theorem size_sum {I : Type} (S : Finset I) (d : I → Y → G) :
    size (∑ i ∈ S, d i) ≤ ∑ i ∈ S, size (d i) := by
  unfold size
  simp only [Finset.sum_apply]
  rw [sum_comm (s := S)]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

theorem scatter_cost {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ V, Vacant m M V D → size (f V (output m (D \ V))) ≤ C) :
    size (scatter m M f D) ≤ 2^D.card * C := by
  refine (size_sum _ _).trans ((sum_le_card_nsmul _ _ C
    (fun V hv => hf V (mem_filter.mp hv).2)).trans ?_)
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (card_filter_le D.powerset (fun V => Vacant m M V D)).trans_eq
    (card_powerset D)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
