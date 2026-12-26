module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Coarse

/-! A normal component in the chosen face separates each retained high label from its own image. The remaining test only involves different labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def diagonal (c : Fin 3) (hc : c ≠ 0) : Normal :=
  Normal.diag 0 c (Ne.symm hc) 1 (.inl rfl)

theorem diagonal_ht (hc : c ≠ 0) (x : Site) : (diagonal c hc).ht x = x 0 + x c := by
  change x 0 + 1 * x c = _
  rw [one_mul]

variable {v : Normal}

def Forward (v : Normal) := v = .axis 0 ∨ ∃ c hc, v = diagonal c hc

theorem Forward.face (hv : Forward v) : Cumulant.Model.IsFace v := by
  rcases hv with rfl | ⟨c,hc,rfl⟩
  · exact .inl ⟨0,rfl⟩
  · exact .inr ⟨0,c,Ne.symm hc,1,.inl rfl,rfl⟩

theorem Forward.opposite (hv : Forward v) (p : ℤ) (x : Site) (w : ℕ) (hx : p + w ≤ x 0) :
    v.ht (reflect p x) + 2*w ≤ v.ht x := by
  rcases hv with rfl | ⟨c,hc,rfl⟩
  · change 2*reflect p x 0 + 2*w ≤ 2*x 0
    simp only [reflect,Matrix.cons_val_zero]
    omega
  · rw [diagonal_ht,diagonal_ht]
    fin_cases c <;> simp_all [reflect] <;> omega

theorem fine_clear_by (h : A.Good g W R k K ε b) (hρ : 4*ρ ≤ g)
    (ht : ∀ t ∈ F, Sum.inl t ∈ D) (ho : ∀ t ∈ F, t ∉ A.T)
    (hv : Forward v) (hz : z ∈ fineBases A K W r ξ D F)
    (hsep : ∀ t : ↥F, ∀ a ∈ D, a ≠ left n F t → ∀ j : Bool,
      (if 1 < #F then 3*(A.w (A.l t):ℤ) else A.w (A.l t) + 4*ρ) ≤ |center z v t - v.ht (rear A r z (a,j))|) :
    Clear (single n (S := F)) (Box.ends D) (singles n F)
      (rear A r z) v (center z v) (center z v) (fun t => A.w (A.l t)) ρ := by
  have hsmall (t : ↥F) := hρ.trans (h.layers.depth (A.l t)).1
  refine ⟨fun _ => le_rfl,?_,?_,?_⟩
  · intro t a ha
    rw [mem_singleton.1 ha,single_rear hz t]
    exact ⟨le_rfl,le_rfl⟩
  · intro t j hne
    have he := (left n F).injective.ne hne
    have hl := hsep t (left n F j) (ht _ j.2) (Ne.symm he) false
    have hr := hsep j (left n F t) (ht _ t.2) he false
    have hmany := one_lt_card.2 ⟨t.val,t.2,j.val,j.2,fun e => hne (Subtype.ext e)⟩
    rw [single_rear hz j,ite_eq_left hmany] at hl
    rw [single_rear hz t,ite_eq_left hmany] at hr
    change 3*(A.w (A.l t):ℤ) ≤ |center z v t - center z v j| at hl
    change 3*(A.w (A.l j):ℤ) ≤ |center z v j - center z v t| at hr
    rw [abs_sub_comm,abs_eq_max_neg] at hr
    rw [abs_eq_max_neg] at hl
    have := hsmall t
    have := hsmall j
    omega
  · rintro t ⟨a,j⟩ ha he
    have := hsmall t
    by_cases hne : a = left n F t
    · subst a
      cases j
      · exact (he (mem_singles.2 ⟨t,mem_singleton_self _⟩)).elim
      · left
        have hv' := hv.opposite A.p (z (left n F t)).1 (A.w (A.l t))
          (first_depth h (Resample.pinned_mem.1 (Resample.Chart.mem_bases.1 hz).1).1
            (ht _ t.2) (ho _ t.2))
        change v.ht (reflect A.p (z (left n F t)).1) + 4*ρ ≤ v.ht (z (left n F t)).1 - A.w (A.l t)
        omega
    · have hl := hsep t a (mem_over.1 ha) hne j
      rw [abs_eq_max_neg] at hl
      split at hl <;> omega

theorem fine_clear (h : A.Good g W R k K ε b) (hρ : 4*ρ ≤ g)
    (ht : ∀ t ∈ F, Sum.inl t ∈ D) (ho : ∀ t ∈ F, t ∉ A.T)
    (hv : Forward v) (hz : z ∈ fineBases A K W r ξ D F)
    (hsep : ∀ t : ↥F, ∀ a ∈ D, a ≠ left n F t → ∀ j : Bool,
      3*(A.w (A.l t):ℤ) ≤ |center z v t - v.ht (rear A r z (a,j))|) :
    Clear (single n (S := F)) (Box.ends D) (singles n F)
      (rear A r z) v (center z v) (center z v) (fun t => A.w (A.l t)) ρ := by
  refine fine_clear_by h hρ ht ho hv hz fun t a ha he j => ?_
  have hh := hsep t a ha he j
  have := hρ.trans (h.layers.depth (A.l t)).1
  split <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
