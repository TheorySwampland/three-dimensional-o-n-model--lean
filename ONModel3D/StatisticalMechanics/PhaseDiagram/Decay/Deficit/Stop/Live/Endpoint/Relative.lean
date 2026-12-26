module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Center

/-! A surviving subtable with one possible distinguished slot, onset/last.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint


open scoped Classical
open Table.Partition (size)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R k d : ℕ}
    {B : Control.Board μ s w R K J} {j : Fin K} {ξ : Record K}
    {f : ℕ → Record K → Prop} {a δ : ℝ}

variable {r : ℕ} {C : Finset (Fin r)} {U : Set ↥(slab s w R)}

/-- The slot restriction is applied on the common set of surviving sites. -/
def slots (U : Set ↥(slab s w R)) (e : Fin r) (I : Tag R) (i : Fin r) (x : ↥(slab s w R)) :=
  x ∈ U ∧ (i = e → x ∈ I.region s w)

private theorem reorder (hC : C.Nonempty) (e : Fin r) :
    ∃ b : Fin #C ≃ ↥C, e ∈ C → (b ⟨0,card_pos.mpr hC⟩).val = e := by
  let b := C.equivFin.symm
  by_cases he : e ∈ C
  · refine ⟨b.trans (Equiv.swap (b ⟨0,card_pos.mpr hC⟩) ⟨e,he⟩),fun _ => ?_⟩
    simp only [Equiv.trans_apply,Equiv.swap_apply_left]
  exact ⟨b,fun h => (he h).elim⟩

omit [MeasurableSpace Ω] in
private theorem appell {V : Type} (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ)
    (hC : #C ≤ 3) (b : Fin #C ≃ ↥C) (x : ↥C → V) :
    Tensor.appell E Q x = Tensor.third E Q (x ∘ b) := by
  have h (A : Finset ↥C) : #A ≤ 3 := (card_le_univ A).trans (by simpa using hC)
  funext ω
  rw [Table.Partition.third_equiv]
  simp only [Tensor.third,Tensor.appell,ite_eq_left (h _)]

theorem relative (h : Ratio B.T j.val k ξ) (hL : 3 < B.Λ.L) (hJ : 3 ≤ J)
    (ha : 0 ≤ a) (hb : B.inside f a δ j ξ)
    (hlive : ∀ x ∈ U, count B.site x (j.val+1) < B.m)
    (hC : C.Nonempty) (hC' : #C ≤ 3) (e : Fin r) (I : Tag R) :
    size (Cap.relative (B.T.mean j ξ) (B.T.mean k ξ) B.Q (slots U e I) C) ≤
      Cap.factor e (I.width^(δ/2)) C * scale a B.Λ.v ^ #C := by
  let M : Mark R := if e ∈ C then some I else none
  have hM : Cap.factor e (I.width^(δ/2)) C = M.size^(δ/2) := by
    unfold Cap.factor M
    split_ifs
    · rfl
    · exact (Real.one_rpow _).symm
  have hs := B.Λ.v_pos
  have hi := M.size_pos
  rw [hM,size,Real.sqrt_le_iff]
  refine ⟨by unfold scale; positivity,?_⟩
  obtain ⟨b,hb'⟩ := reorder hC e
  refine mass h hL hJ ha hb (card_pos.mpr hC) hC' M _
    (b.symm.arrowCongr (Equiv.refl _)) fun x hx => ?_
  have hx' : ∀ i : ↥C, slots U e I i (x i) := by
    by_contra hn
    exact hx (by rw [Cap.relative,Cap.mask,ite_eq_right hn,zero_mul])
  refine ⟨?_,fun i => hlive (x (b i)) (hx' (b i)).1,?_⟩
  · by_cases he : e ∈ C
    · rw [show M = some I from ite_eq_left he]
      exact ⟨card_pos.mpr hC,(hx' _).2 (hb' he)⟩
    · rw [show M = none from ite_eq_right he]
      trivial
  rw [Cap.relative,Cap.mask,ite_eq_left hx',one_mul,appell _ _ hC' b]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
