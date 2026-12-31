module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Forest

/-! Choose parents simultaneously for a finite family of new sites.
The cut condition includes edges to old registrations. It does
not require an ordering of the contacts in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

variable {M : Type} {S : Finset M} {edge : M → M → Prop}

def Arrivals (S : Finset M) (edge : M → M → Prop) : Prop :=
  ∀ U ⊆ S, U.Nonempty → ∃ x ∈ U, ∃ y, y ∉ U ∧ edge x y

theorem Arrivals.rank (h : Arrivals S edge) :
    ∃ (r : M → ℕ) (p : M → M), ∀ x ∈ S, edge x (p x) ∧ r (p x) < r x := by
  suffices aux : ∀ U ⊆ S, ∀ (r : M → ℕ) (p : M → M) (k : ℕ),
      (∀ y ∉ U, r y ≤ k) →
      (∀ x ∈ S, x ∉ U → edge x (p x) ∧ p x ∉ U ∧ r (p x) < r x) →
      ∃ (r : M → ℕ) (p : M → M), ∀ x ∈ S, edge x (p x) ∧ r (p x) < r x by
    exact aux S Subset.rfl (fun _ => 0) id 0 (fun _ _ => le_rfl)
      (fun _ hx hn => (hn hx).elim)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu r p k hr hp
    by_cases he : U.Nonempty
    · obtain ⟨x,hx,y,hy,ha⟩ := h U hu he
      let r' := fun z => if z = x then k+1 else r z
      let p' := fun z => if z = x then y else p z
      refine ih _ (erase_ssubset hx) ((erase_subset x U).trans hu) r' p' (k+1) ?_ ?_
      · intro z hz
        by_cases h : z = x
        · simp [r',h]
        rw [show r' z = r z from ite_eq_right h]
        exact Nat.le_succ_of_le (hr z fun h' => hz (mem_erase.mpr ⟨h,h'⟩))
      intro z hz hn
      by_cases h : z = x
      · have hne : y ≠ x := fun he => hy (he.symm ▸ hx)
        subst z
        simp only [p',r',ite_eq_left rfl,ite_eq_right hne]
        exact ⟨ha,notMem_mono (erase_subset _ _) hy,Nat.lt_succ_of_le (hr y hy)⟩
      obtain ⟨ha,hb,hc⟩ := hp z hz (fun h' => hn (mem_erase.mpr ⟨h,h'⟩))
      have hd : p z ≠ x := fun he => hb (he.symm ▸ hx)
      simp only [p',r',ite_eq_right h,ite_eq_right hd]
      exact ⟨ha,notMem_mono (erase_subset _ _) hb,hc⟩
    refine ⟨r,p,fun x hx => ?_⟩
    obtain ⟨ha,_,hb⟩ := hp x hx (fun ht => he ⟨x,ht⟩)
    exact ⟨ha,hb⟩

theorem Arrivals.forest {z : M → Space} {b : M → ℕ} {l : ℕ → ℝ}
    (h : Arrivals S (fun x y => b y ≤ b x ∧ dist (z x) (z y) ≤ l (b x))) :
    ∃ F : Forest M, F.event = S ∧ F.pos = z ∧ F.birth = b ∧
      ∀ j, ∀ x ∈ F.present j, F.length x ≤ l j := by
  obtain ⟨r,p,hp⟩ := h.rank
  refine ⟨⟨S,z,b,r,p,fun x hx => (hp x hx).1.1,fun x hx => (hp x hx).2⟩,
    rfl,rfl,rfl,fun j x hx => ?_⟩
  change x ∈ S.filter (fun t => b t = j) at hx
  obtain ⟨hh,rfl⟩ := mem_filter.mp hx
  exact (hp x hh).1.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
