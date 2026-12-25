module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantBound

/-! The visits of the pendants of a torus are valid visits for the data of the pendant
graph, moderate.md, section 四. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}

/-- The visits of the pendants are valid with an absolute constant. -/
theorem valid_pendants (hab : a ≠ b) {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) {s h q l : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hl : 0 < l)
    (e : Fin (Fintype.card T) ≃ T) {m : ℕ} (axes : Fin (m + 1) → Residual a b)
    (ha : Function.Bijective axes) :
    (pendants β p s h hab e axes q l).Valid (pendantData β p s h hab) (Real.exp 64) where
  h_pos := hh
  p_pos := hq
  p_le := hq1
  l_pos := hl
  site_injective := Sum.inr_injective.comp e.injective
  rest_injective := Sum.inl_injective.comp e.injective
  site_ne_rest i j := Sum.inr_ne_inl
  site_or_rest v := by
    rcases v with t | t
    · exact .inr ⟨e.symm t, congrArg Sum.inl (e.apply_symm_apply t)⟩
    · exact .inl ⟨e.symm t, congrArg Sum.inr (e.apply_symm_apply t)⟩
  axes_bijective := ha
  field_site i := rfl
  read_zero i ω z hi := by
    change visited hab _ e l _ (lift hab z) i.val = ∅
    rw [hi]
    rfl
  read_succ i j ω z hij v := by
    change v ∈ visited hab _ e l _ (lift hab z) j.val ↔ _
    have hw : (ω ∘ e.symm) (e ⟨i.val, i.isLt⟩) = ω i := congrArg ω (e.symm_apply_apply i)
    have hp : z ∈ (pendants β p s h hab e axes q l).pick ω i ↔
        l ≤ look hab (pendantAction β p a b s h) (fun η => (η (.inr (e ⟨i.val, i.isLt⟩))).val a)
            (visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) (lift hab z) i.val)
              (lift hab z) ∧ (ω ∘ e.symm) (e ⟨i.val, i.isLt⟩) = true := by
      rw [hw]
      rfl
    rw [hij, Record.visited_succ, Record.step, dite_eq_left i.isLt, hp]
    split_ifs with hc
    · rw [Finset.mem_insert, or_comm]
      exact or_congr_right (and_iff_left hc).symm
    · exact ⟨.inl, fun h => h.elim id fun h' => (hc h'.2).elim⟩
  known_x i ω z z' hz := by
    have h1 := visited_table hab (pendantAction β p a b s h) e l (ω ∘ e.symm) i z z' hz
    change first β p s h (e i) hab (visited hab _ e l _ (lift hab z) i) _ =
      first β p s h (e i) hab (visited hab _ e l _ (lift hab z') i) _
    rw [h1]
    exact reads_lift hab (Record.known_look hab) z z' hz
  known_d i ω z z' hz := by
    have h1 := visited_table hab (pendantAction β p a b s h) e l (ω ∘ e.symm) i z z' hz
    change second _ β p s h (e i) hab (visited hab _ e l _ (lift hab z) i) _ =
      second _ β p s h (e i) hab (visited hab _ e l _ (lift hab z') i) _
    rw [h1]
    exact reads_lift hab (Record.known_look hab) z z' hz
  causal i ω ω' hω := by
    have h1 (z : Table (Vertex T) (Residual a b)) :
        visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) (lift hab z) i =
          visited hab (pendantAction β p a b s h) e l (ω' ∘ e.symm) (lift hab z) i :=
      visited_congr hab _ e l i (fun j hj => by
        simpa only [Function.comp_apply, e.symm_apply_apply] using hω j hj) _
    refine ⟨funext h1, funext fun z => ?_, funext fun z => ?_⟩
    · exact congrArg (fun S => first β p s h (e i) hab S (lift hab z)) (h1 z)
    · exact congrArg (fun S => second (axes 0).val β p s h (e i) hab S (lift hab z)) (h1 z)
  measurable_x i ω := measurable_first hab p e axes ω i
  measurable_d i ω := measurable_second hab p e axes ω i
  x_nonneg i ω z := (first_pos hab p hβ hs hs1 hh hh1 e axes ω i z).le
  x_le_one i ω z := first_le_one hab p e axes ω i z
  d_le_one i ω z := second_le_one hab p e axes ω i z
  tower i ω G hG hk := visit_tower hab p e axes ω i hG hk
  bound i ω A w w' w'' hA hk hx h1 h2 hw η hη :=
    visit_bound hab p hβ hs hs1 hh hh1 e axes hl i ω hA hk hx h1 h2 hw hη

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
