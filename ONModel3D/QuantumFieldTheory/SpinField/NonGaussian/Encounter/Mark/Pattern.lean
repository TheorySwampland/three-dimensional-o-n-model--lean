module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Functional

/-! On a finite graph a marked sample is read only through site
membership and the two strict orders. Record these finite data before
summing over arbitrarily long bond lists. No bound on the raw visit
indices is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

variable {I : Type}

private abbrev Pattern (I : Type) := (I → Prop) × (I → I → Prop) × (I → I → Prop)

private def pattern (loc : I ↪ Site) (s : Sample) : Pattern I :=
  (fun i => loc i ∈ s.marks, fun i j => s.first (loc i) < s.first (loc j),
    fun i j => s.second (loc i) < s.second (loc j))

private instance : Nonempty Sample :=
  ⟨⟨∅,fun _ => 0,fun _ => 0,fun _ => 0,by simp,by simp⟩⟩

private def decode (loc : I ↪ Site) (e : Fin 4 → Site) (p : Pattern I) : Sample :=
  { Function.invFun (pattern loc) p with endpt := e }

def representative (loc : I ↪ Site) (e : Fin 4 → Site) (s : Sample) : Sample :=
  decode loc e (pattern loc s)

variable (loc : I ↪ Site) (e : Fin 4 → Site)

private theorem pattern_eq (s : Sample) :
    pattern loc (representative loc e s) = pattern loc s :=
  Function.invFun_eq (f := pattern loc) ⟨s,rfl⟩

theorem representative_visit (x : I) (s : Sample) :
    visit (loc x) (representative loc e s) = visit (loc x) s := by
  have he : (loc x ∈ (representative loc e s).marks) = (loc x ∈ s.marks) :=
    congrArg (fun f => f.1 x) (pattern_eq loc e s)
  simp only [visit,he]

theorem representative_chain {m : ℕ} (l : ℕ) (X : Fin m → I)
    (s : Sample) (hs : s.endpt = e) :
    chain l (loc ∘ X) (representative loc e s) = chain l (loc ∘ X) s := by
  have hp (i : I) : (loc i ∈ (representative loc e s).marks) = (loc i ∈ s.marks) :=
    congrArg (fun f => f.1 i) (pattern_eq loc e s)
  have h₁ (i j : I) : ((representative loc e s).first (loc i) <
      (representative loc e s).first (loc j)) = (s.first (loc i) < s.first (loc j)) :=
    congrArg (fun f => f.2.1 i j) (pattern_eq loc e s)
  have h₂ (i j : I) : ((representative loc e s).second (loc i) <
      (representative loc e s).second (loc j)) = (s.second (loc i) < s.second (loc j)) :=
    congrArg (fun f => f.2.2 i j) (pattern_eq loc e s)
  have he : (representative loc e s).endpt = s.endpt := hs.symm
  have ht : ((∀ i, (loc ∘ X) i ∈ (representative loc e s).marks) ∧
      Good (representative loc e s).first (representative loc e s).second
        (representative loc e s).endpt l (loc ∘ X)) ↔
      ((∀ i, (loc ∘ X) i ∈ s.marks) ∧ Good s.first s.second s.endpt l (loc ∘ X)) := by
    simp only [Good,Ordered,StrictMono,StrictAnti,Function.comp_apply]
    simp only [hp,h₁,h₂,he]
  classical
  unfold chain
  exact if_congr ht rfl rfl

theorem representative_bound [Fintype I] (F : Sample → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |F (representative loc e s)| ≤ M := by
  obtain ⟨C,h⟩ := Finite.bddAbove_range (fun p : Pattern I => |F (decode loc e p)|)
  exact ⟨max 0 C, le_max_left _ _,fun s => (h (Set.mem_range_self (pattern loc s))).trans
    (le_max_right _ _)⟩

variable [DecidableEq I] [Fintype I]

theorem functional_congr (a b c d : I) (k : List (I × I)) {F G : Sample → ℝ}
    (h : ∀ s : Sample, s.endpt = endpoints loc a b c d → F s = G s) :
    functional loc a b c d k F = functional loc a b c d k G := by
  apply Trail.pair_congr
  intro t u _ _ _ _
  exact average_congr _ fun _ _ => h _ rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
end
