module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Symmetry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Relabel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Gram.Pair

/-! The many-column identity slow/fold.md (10). All columns use the same shift;
only the zero-field cumulants of blocks crossing columns remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition

variable {m b : ℕ} {J V Ω : Type} [DecidableEq J] {E F : (Ω → ℝ) → ℝ}
    {Q : V → Ω → ℝ} {u : V → ℝ}

/-- The cumulants removed after translating the linear term. -/
def centered (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ) : Family J V :=
  tuned E (fun _ => Q) (fun _ => u)

theorem wick_centered (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ)
    (x : J → V) (B : Finset J) (ω : Ω) :
    wick (coefficients (centered E Q u) x) (fun i => Q (x i) ω) B =
      shifted E Q u (fun a : ↥B => x a.val) ω := by
  have h := jet_extend (linearOn_eval Q ω) (centered E Q u) B x
  rw [← mean_wick (linearOn_eval Q ω J x),centered,jet_tuned] at h
  exact h.symm

theorem column (x : Slot m b → V) (i : Fin m) (ω : Ω) :
    wick (coefficients (centered E Q u) x) (fun a => Q (x a) ω)
      (univ.filter fun a => a.1 = i) = shifted E Q u (fun a => x (i,a)) ω := by
  let D := univ.filter fun a : Slot m b => a.1 = i
  let e : Fin b ≃ ↥D :=
    { toFun := fun j => ⟨(i,j),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      invFun := fun a => a.val.2
      left_inv := fun _ => rfl
      right_inv := fun a => Subtype.ext (Prod.ext ((mem_filter.mp a.property).2).symm rfl) }
  rw [wick_centered]
  exact congrFun (shifted_equiv E Q u e (fun a => x a.val)).symm ω

def blocks (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) : Family J V :=
  fun _ => Tensor.joint E Q

theorem cross_centered (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ)
    (x : Slot m b → V) :
    cross Prod.fst (coefficients (centered E Q u) x) =
      cross Prod.fst (coefficients (blocks E Q) x) := by
  ext B
  unfold cross Series.cut
  split_ifs with h
  · have h₂ : #B ≠ 1 := by
      intro hk
      obtain ⟨i,rfl⟩ := card_eq_one.mp hk
      exact h fun a ha b hb => congrArg Prod.fst ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    simp only [coefficients,centered,tuned,ite_eq_right h₂,add_zero]
    rfl
  · rfl

/-- The many-column moment decomposed over the subset of mixed positions. -/
theorem expansion (hF : LinearOn F Q) (E : (Ω → ℝ) → ℝ) (u : V → ℝ)
    (x : Slot m b → V) :
    F (fun ω => ∏ i, shifted E Q u (fun a => x (i,a)) ω) =
      ∑ A : Finset (Slot m b), F (shifted E Q u (fun a : ↥(Aᶜ) => x a.val)) *
        expo (cross Prod.fst (coefficients (blocks E Q) x)) A := by
  have h := mean_groups (hF _ x) Prod.fst (coefficients (centered E Q u) x) univ
  simp_rw [column,cross_centered,powerset_univ] at h
  let e : Equiv.Perm (Finset (Slot m b)) := ⟨compl,compl,compl_compl,compl_compl⟩
  refine h.trans (Fintype.sum_equiv e _ _ fun A => ?_)
  rw [show e A = Aᶜ from rfl,compl_compl,← compl_eq_univ_sdiff]
  exact congrArg (· * _) (congrArg F (funext fun ω => wick_centered _ _ _ _ _ ω))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
