module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Seam

/-! Starting from a genuine separating layer, delete seams in a
specified order. The current conditioning sites must remain available
at the time of each deletion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

variable {I : Finset Site}

variable {S J E : Set Site} {n : ℕ}

theorem begin_shell (hz : IsBoundedObservable Z) (hd : DependsOn Z (I : Set Site))
    (hx : Valid X) (hs : DependsOn X D) (he : D ∩ (I : Set Site) ⊆ rim I) :
    Change Z X (predictOld (rim I) X) 0 := by
  have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have h₀ := projected_integral (hx.int vacuum) hv.1
    (A := (rim I : Set Site)) (fun _ _ _ => rfl) ((hx.mul hv).int vacuum)
  simp only [mul_one] at h₀
  have h₁ := (Resets.finite I).pair he hz.1 hx.1 hd hs
    (integrable_product (hz.integrable (freeState betaChi)) hx)
  exact ⟨predictOld_valid _ hx,by rw [h₀,sub_self,abs_zero],by rw [h₁,sub_self,abs_zero]⟩

inductive Deletions (Z : Reading) (C ε : ℝ) (E : Set Site) : ℕ → Set Site → Prop
  | done {D : Set Site} (endpoints : D ⊆ E) : Deletions Z C ε E 0 D
  | remove {D S J : Set Site} {I : Finset Site} {n : ℕ}
      (inside : S ⊆ I) (record : J ⊆ I) (keep : J ⊆ D \ S)
      (cover : D ∩ (I : Set Site) ⊆ S ∪ J)
      (charge : DependsOn Z (I : Set Site)ᶜ) (bound : PatchBound Z (rim I) C)
      (cost : Defect S J (rim I) ε)
      (next : Deletions Z C ε E n (D \ S)) : Deletions Z C ε E (n+1) D

theorem Deletions.read (h : Deletions Z C ε E n D)
    (hz : IsBoundedObservable Z) (hn : ∀ σ, 0 ≤ Z σ) (hc : 1 ≤ C)
    (hx : Valid X) (hd : DependsOn X D) :
    ∃ Y : Reading, Change Z X Y (n * Real.sqrt (C*(2*ε))) ∧ DependsOn Y E := by
  induction h generalizing X with
  | done he =>
    refine ⟨X,?_,hd.mono he⟩
    simpa using Change.refl Z hx
  | @remove D S J I n hs hj hk hu hZ hb he _ ih =>
    have h₁ : D ∩ collar I ⊆ S ∪ J ∪ rim I := by
      rintro x ⟨hx,hi|hr⟩
      · exact .inl (hu ⟨hx,hi⟩)
      exact .inr hr
    have h₂ := (seam hs hj he).change Set.subset_union_right
      (Set.union_subset_union (Set.union_subset hs hj) Set.Subset.rfl)
      h₁ hz hn hZ hx hd hc hb
    have h₃ : DependsOn (average Sᶜ J X) (D \ S) :=
      (average_scope Sᶜ J hd).mono (Set.union_subset (fun x (h : x ∈ D ∩ Sᶜ) => ⟨h.1,h.2⟩) hk)
    obtain ⟨Y,hy,hy'⟩ := ih h₂.valid h₃
    refine ⟨Y,?_,hy'⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact h₂.trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
