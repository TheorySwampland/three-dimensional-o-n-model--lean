module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Pairing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Result

/-! A single corrected column as a family of two-sided series evaluated on the empty right
entry. Thus the same homogeneous insertions apply to both kinds of observation equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record)
open Pair (Form Natural value)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  {Q : V → Ω → ℝ} {F : Ω → ℝ}

theorem single_univ (k : ℕ) (ξ : Record K) (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F)
    (a : Entry V) :
    T.column (fun B => #B ≤ 3) F (fun i => Q (a.2 i)) k ξ univ = T.single Q F k ξ a := by
  let f (i : Fin a.1) := Q (a.2 i)
  let E := T.mean k ξ
  let κ := fun B => if #B ≤ 3 then Tensor.cumulant E f B else 0
  have h₁ : moments E (fun _ => 1) f = moment E f := by
    funext B
    simp [moments,moment]
  have h₂ : (fun ω => T.density k ξ ω * (F ω * T.reading Q k ξ a ω)) =
      fun ω => ∑ B : Finset (Fin a.1), Tensor.removal κ Bᶜ *
        (T.density k ξ ω * (F ω * ∏ i ∈ B, f i ω)) := by
    funext ω
    change T.density k ξ ω * (F ω * (∑ B : Finset (Fin a.1),
      (∏ i ∈ B, f i ω) * Tensor.removal κ Bᶜ)) = _
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₃ (B : Finset (Fin a.1)) :
      expo (-cut (fun B => #B ≤ 3) (loga (moment E f))) (univ \ B) =
        Tensor.removal κ Bᶜ := by
    rw [← compl_eq_univ_sdiff]
    rfl
  change corrected _ (moments E (fun _ => 1) f) (moments E F f) univ = _
  rw [h₁,corrected,mul_comm,Series.mul_apply,powerset_univ,single,mean,h₂,
    integral_finsetSum _ fun B _ => ((hF.mul (Tame.prod B (fun i => hQ (a.2 i)))).integrable
      (T.density_integrable _ _)).const_mul _,sum_div]
  refine sum_congr rfl fun B _ => ?_
  rw [h₃,integral_const_mul,mul_div_assoc,mul_comm]
  rfl

theorem single_perm (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : ℕ) (ξ : Record K) (r : ℕ)
    (π : Equiv.Perm (Fin r)) (x : Fin r → V) :
    T.single Q F k ξ ⟨r,x ∘ π⟩ = T.single Q F k ξ ⟨r,x⟩ := by
  simp only [single,reading,third_equiv]

/-- No slots on the right. -/
abbrev blank (V : Type) : Entry V := ⟨0,Fin.elim0⟩

theorem inl_univ {r : ℕ} :
    univ.map (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin 0) = univ := by
  ext i
  rcases i with i | i
  · simp
  · exact i.elim0

theorem inl_pure {r : ℕ} (B : Finset (Fin r)) : Table.Partition.Pure
    (B.map (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin 0)) ↔ #B ≤ 3 := by
  rw [Table.Partition.Pure,card_map,and_iff_right]
  intro i hi j hj
  obtain ⟨x,_,rfl⟩ := mem_map.mp hi
  obtain ⟨y,_,rfl⟩ := mem_map.mp hj
  rfl

variable (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : Fin K) (ξ : Record K)

/-- The series of a column and its auxiliary right slots. -/
def readForm (l : ℕ) (ξ : Record K) : Form V :=
  fun a b => T.column Table.Partition.Pure F (slots Q a b) l ξ

/-- The numerator of the noise coefficient. -/
def glowForm : Form V := fun a b => noiseTerm Table.Partition.Pure (T.drift k ξ)
  (moments (T.mean k.val ξ) (fun _ => 1) (slots Q a b))
  (moments (T.mean k.val ξ) (T.signal k ξ) (slots Q a b))
  (moments (T.mean k.val ξ) F (slots Q a b))
  (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) (slots Q a b))

theorem natural_read (l : ℕ) (ξ : Record K) : Natural (T.readForm Q F l ξ) := by
  intro a b r s i j
  simp only [readForm,column,pull_corrected _ _ _ (Pair.map_pure i j),Low.moments_pull,slots_map]

theorem natural_glow : Natural (T.glowForm Q F k ξ) := by
  intro a b r s i j
  simp only [glowForm,pull_noiseTerm _ _ _ (Pair.map_pure i j),Low.moments_pull,slots_map]

theorem read_blank {Q : V → Ω → ℝ} {F : Ω → ℝ} (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F)
    (l : ℕ) (ξ : Record K) (a : Entry V) :
    value (T.readForm Q F l ξ) a (blank V) = T.single Q F l ξ a := by
  let e : Fin a.1 ↪ Fin a.1 ⊕ Fin 0 := Function.Embedding.inl
  have h := congrFun (pull_corrected e Table.Partition.Pure (fun B => #B ≤ 3) inl_pure
    (moments (T.mean l ξ) (fun _ => 1) (slots Q a (blank V)))
    (moments (T.mean l ξ) F (slots Q a (blank V)))) univ
  rw [pull,show univ.map e = univ from inl_univ,Low.moments_pull,Low.moments_pull] at h
  exact h.trans (T.single_univ l ξ hQ hF a)

theorem glow_blank (a : Entry V) :
    T.glow Q F k ξ a = value (T.glowForm Q F k ξ) a (blank V) / (1 - T.drift k ξ ^ 2) := by
  let e : Fin a.1 ↪ Fin a.1 ⊕ Fin 0 := Function.Embedding.inl
  have h := congrFun (pull_noiseTerm e Table.Partition.Pure (fun B => #B ≤ 3) inl_pure
    (T.drift k ξ) (moments (T.mean k.val ξ) (fun _ => 1) (slots Q a (blank V)))
    (moments (T.mean k.val ξ) (T.signal k ξ) (slots Q a (blank V)))
    (moments (T.mean k.val ξ) F (slots Q a (blank V)))
    (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) (slots Q a (blank V)))) univ
  rw [Low.moments_pull,Low.moments_pull,Low.moments_pull,Low.moments_pull,pull,
    show univ.map e = univ from inl_univ] at h
  exact congrArg (· / (1 - T.drift k ξ ^ 2)) h.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
