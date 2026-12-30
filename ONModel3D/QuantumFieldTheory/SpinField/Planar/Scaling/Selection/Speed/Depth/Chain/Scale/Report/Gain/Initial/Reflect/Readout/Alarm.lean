module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Mirror.Shell

/-! Transport of one clump alarm and the necessary fault in its core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Finset
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {K : ℕ} {b b' : Bands K} {j : Fin (K^2+1)} {e : Bool × Bool}
    {θ δ η η' : ℝ} {L T L' T' : Site → ℝ}

private theorem all_map {z : Site} {n : ℕ} (ψ : Equiv.Perm Site)
    (hψ : ∀ i, i ∈ box n ↔ ψ i ∈ moveBox z (box n))
    {P Q : Site → Prop} (h : ∀ i ∈ box n, P (ψ i) ↔ Q i) :
    (∀ i ∈ moveBox z (box n), P i) ↔ (∀ i ∈ box n, Q i) := by
  refine ⟨fun hp i hi => (h i hi).mp (hp _ ((hψ i).mp hi)),fun hq i hi => ?_⟩
  obtain ⟨x,rfl⟩ := ψ.surjective i
  exact (h x ((hψ x).mpr hi)).mpr (hq _ ((hψ x).mpr hi))

/-- Transport an alarm by a spatial permutation. Equality of the
underlying two fields is needed only through the tested edge. -/
theorem alarm_map {z : Site} (ψ : Equiv.Perm Site) (h₀ : ψ 0 = z)
    (hψ : ∀ n i, i ∈ box n ↔ ψ i ∈ moveBox z (box n))
    (hL : ∀ i ∈ box (b.edge j), L (ψ i) = L' i)
    (hT : ∀ i ∈ box (b.edge j), T (ψ i) = T' i) :
    alarm L T θ δ η b z j e ↔ alarm L' T' θ δ η b 0 j e := by
  have hc := Critical.Cut.box_subset (b.inside j)
  have he : L z = L' 0 := by
    simpa only [h₀] using hL 0 (Stress.Fixed.Construction.WallGate.origin_mem _)
  have hs : ∑ i ∈ moveBox z (box (b.core j)), T i = ∑ i ∈ box (b.core j), T' i := by
    symm
    refine sum_bij (fun i _ => ψ i) (fun i hi => (hψ _ _).mp hi)
      (fun _ _ _ _ h => ψ.injective h) ?_ (fun i hi => (hT i (hc hi)).symm)
    intro i hi
    obtain ⟨x,rfl⟩ := ψ.surjective i
    exact ⟨x,(hψ _ _).mpr hi,rfl⟩
  simp only [alarm,Wall.zero_box,he,hs]
  split
  · exact Iff.rfl
  refine and_congr (all_map ψ (hψ _) ?_) (and_congr (all_map ψ (hψ _) ?_) Iff.rfl)
  · intro i hi
    rw [hL i (hc hi)]
  · intro i hi
    rw [← hψ,badPoint,badPoint,hL _ hi,hT _ hi]

theorem alarm_mono (hc : b.core j = b'.core j) (he : b.edge j ≤ b'.edge j)
    (ht : η ≤ η') (h : alarm L T θ δ η' b' 0 j e) : alarm L T θ δ η b 0 j e := by
  simp only [alarm,Wall.zero_box,← hc] at h ⊢
  split at h <;> rename_i h₀
  · rwa [ite_eq_left h₀]
  rw [ite_eq_right h₀]
  exact ⟨h.1,fun i hi => h.2.1 i (Critical.Cut.box_subset he hi),ht.trans_lt h.2.2⟩

theorem alarm_fault (hδ : ((box (b.core j)).card:ℝ)*δ ≤ η)
    (h : alarm L T θ δ η b 0 j e) :
    ∃ i ∈ box (b.core j), badPoint L T θ δ i := by
  by_contra! hn
  have hl (i : Site) (hi : i ∈ box (b.core j)) : |L i| ≤ θ ∧ |T i| ≤ δ :=
    ⟨le_of_not_gt (fun hh => hn i hi (.inl hh)),le_of_not_gt (fun hh => hn i hi (.inr hh))⟩
  have ht : |∑ i ∈ box (b.core j), T i| ≤ η :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ
      (fun i hi => (hl _ hi).2)).trans (by rw [nsmul_eq_mul]; exact hδ))
  have ho (s : Bool) (x : ℝ) : orient s x ≤ |x| := by
    unfold orient
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  simp only [alarm,Wall.zero_box] at h
  split at h
  · exact h.not_ge ((ho _ _).trans (hl _ (Stress.Fixed.Construction.WallGate.origin_mem _)).1)
  exact h.2.2.not_ge ((ho _ _).trans ht)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
