module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Design
import Mathlib.Tactic.Positivity

/-! The original grid and every child grid can be chosen with a
single accuracy requirement. A finer grid is allowed independently
at each use of the design. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross

open MeasureTheory StatisticalMechanics NonGaussian Critical Filter
open Stress.Fixed.Construction
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Sheet (Projects)
open Split (Frozen Sufficient envelope)

variable {ν : Mesh.Grid.Law} {q r : ℕ} {ε m : ℝ} {H : Type}
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

structure Menu (D : Design ν ε q r m) (P : Plan H (volume : Measure (Heights q))) : Prop where
  precise : Draw.Precise P ν r m D.test.τ
  frozen : Frozen P ν r m D.t.δ
  child : ∀ n ≤ r, Sufficient (Row q n) (envelope q n m 1) D.test.δ P.m

variable {P : Plan H (volume : Measure (Heights q))} {D : Design ν ε q r m}

theorem Menu.projects (h : Menu D P) (c : Site) (L : ℕ) :
    Projects ν q r m D.test.τ (Draw.grid P ν c L r m) := ⟨Draw.Precise.rebuild h.precise c L⟩

omit [Fintype H] [MeasurableSingletonClass H] in
theorem accuracy {R R' d d' : ℝ} (h : P.Accurate R d) (hr : R' ≤ R) (hd : d ≤ d') :
    P.Accurate R' d' :=
  ⟨fun x y he => (h.1 x y he).trans_le hd,
    lt_of_le_of_lt (add_le_add hr le_rfl) h.2.1,h.2.2.trans_le hd⟩

theorem Design.menu (D : Design ν ε q r m) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {P : Plan H (volume : Measure (Heights q))}, P.Accurate R d → Menu D P := by
  obtain ⟨R,d,hR,hd,hg⟩ := Draw.grid_copy q r m D.test.reserve
  obtain ⟨d',hd',hf⟩ := Split.freeze_cost q r m D.t.positive
  have h : ∀ᶠ s : ℕ in atTop, ∀ n : Fin (r+1),
      Sufficient (Row q n.val) (envelope q n.val m 1) D.test.δ s :=
    Filter.eventually_all.mpr fun n =>
      Split.sufficiently_fine _ (Split.envelope_nonneg ..) D.test.δ_pos
  obtain ⟨s,hs⟩ := h.exists_forall_of_atTop
  refine ⟨max R s,min d d',hR.trans_le (le_max_left _ _),lt_min hd hd',?_⟩
  intro H _ _ _ P hp
  refine ⟨hg (accuracy hp (le_max_left _ _) (min_le_left _ _)) hν,
    hf (accuracy hp le_rfl (min_le_right _ _)) hν,fun n hn => ?_⟩
  have hsm : (s:ℝ) ≤ P.m := le_trans (le_max_right R s)
    ((le_add_of_nonneg_right zero_le_one).trans hp.2.1.le)
  exact hs P.m (Nat.cast_le.mp hsm) ⟨n,Nat.lt_succ_of_le hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cross
end
