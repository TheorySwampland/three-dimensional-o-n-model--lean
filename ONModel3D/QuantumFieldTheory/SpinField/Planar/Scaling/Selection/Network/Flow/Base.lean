module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Solve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The reference sheet of a marked magnetic diagram. The same unweighted
readings hold at every nonnegative width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound diagram)
open Diagram (Graph)

variable {A B C b Δ : ℝ} {κ : Type} [Fintype κ] {K : Kernel 2} {k : Kit κ}

theorem load_scale (B C u : ℝ) (w : Family) (a : Critical.Spacing) :
    load B C u ⟨w.1,Item.scale a ∘ w.2⟩ = load B C u w := by
  simp only [load,count_scale,expense_scale]

theorem plot_load (h : Sound K Δ k A B) (hC : 0 < C)
    (hb : Diagram.Weight.Bound C (fun ω : Graph A B => diagram K Δ k B ω.2.val))
    {w : Family} (hw : Legal A B w.2) {u : ℝ} (hu : 0 ≤ u) :
    |plot K Δ k B w| ≤ load B C u w := by
  have hp := markPrice_pos h.pos
  have hB : 4 * Real.exp 1 ≤ B := by
    have hA := pow_le_pow_left₀ (by norm_num) h.protect 2
    linarith only [Real.exp_one_lt_three,hA,h.ratio]
  refine (plot_bound h hb hw).trans (le_trans ?_
    (le_mul_of_one_le_right (by positivity : 0 ≤ C^w.1 * markPrice B^(count w.2))
      (Real.one_le_exp (mul_nonneg hu (zero_le_one.trans (expense_nonneg B w.2))))))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _)
  exact markPrice_twenty hB (count w.2)

/-- The sheet of weighted readings at the reference law. -/
def baseline (b : ℝ) (h : Sound K Δ k A B) (hC : 0 < C)
    (hb : Diagram.Weight.Bound C (fun ω : Graph A B => diagram K Δ k B ω.2.val)) : Sheet A B b :=
  Table.ofBound (fun q => plot K Δ k B q.2.val / load B C (max 0 q.1.val) q.2.val)
    (((measurable_plot h).comp
      ((measurable_subtypeVal.comp measurable_snd).subtype_mk (p := fun w : Family => Legal A B w.2)
        (h := fun q => q.2.property.1))).div ((measurable_load B C).comp
          ((measurable_const.max (Width.measurable_val.comp measurable_fst)).prodMk
            (measurable_subtypeVal.comp measurable_snd)))) 1 fun q => by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (load_pos h.pos hC _ _),
      div_le_one (load_pos h.pos hC _ _)]
    exact plot_load h hC hb q.2.property.1 (le_max_left _ _)

theorem baseline_apply (h : Sound K Δ k A B) (hC : 0 < C)
    (hb : Diagram.Weight.Bound C (fun ω : Graph A B => diagram K Δ k B ω.2.val))
    (w : Index A B b) {u : Width} (hu : 0 ≤ u.val) :
    baseline b h hC hb (u,w) = plot K Δ k B w.val / load B C u.val w.val := by
  change plot K Δ k B w.val / load B C (max 0 u.val) w.val = _
  rw [max_eq_right hu]

open scoped Classical in
/-- The readings on legal families, extended by zero. -/
def reference (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (A B : ℝ) (w : Family) : ℝ :=
  if Legal A B w.2 then plot K Δ k B w else 0

theorem reference_eq {w : Family} (hw : Legal A B w.2) :
    reference K Δ k A B w = plot K Δ k B w := by rw [reference,ite_eq_left hw]

theorem reference_empty (h₀ : Mobius.Table.value K 1 = 1) {w : Family} (hw : w.1 = 0) :
    reference K Δ k A B w = 1 := by
  have he : IsEmpty (Fin w.1) := by rw [hw]; exact Fin.isEmpty'
  have he' : IsEmpty (Diagram.Branch (form (kinds w))) := by
    rw [← Fintype.card_eq_zero_iff,Diagram.Forest.card_branch,endpoints_form,hw]
  rw [reference_eq (fun {i} => isEmptyElim i),plot,diagram,Finset.prod_of_isEmpty,h₀]

/-- The reference sheet gives the same readings at all widths. -/
theorem baseline_steady (hb : 1 < b) (h : Sound K Δ k A B) (hC : 0 < C)
    (hU : Diagram.Weight.Bound C (fun ω : Graph A B => diagram K Δ k B ω.2.val))
    (h₀ : Mobius.Table.value K 1 = 1) :
    Steady C (zero_lt_one.trans hb) (baseline b h hC hU) (reference K Δ k A B) := by
  intro u
  funext w
  unfold value
  split_ifs with hw
  · exact (reference_empty h₀ hw).symm
  let a := step b (zero_lt_one.trans hb) (-period B b w)
  let y := shrink B b (zero_lt_one.trans hb) w
  have hy : Legal A B y.2 ↔ Legal A B w.2 := legal_scale a w.2
  by_cases hl : Legal A B w.2
  · let t : Index A B b := ⟨y,hy.mpr hl,shrink_breadth h.large hb hw⟩
    rw [out_apply (baseline b h hC hU) u.width t,baseline_apply h hC hU t (u := u.width) u.nonneg,reference_eq hl]
    have hp : plot K Δ k B t.val = plot K Δ k B w := plot_scale h a hl
    have hl' : load B C u.width.val t.val = load B C u.width.val w := load_scale B C _ w a
    rw [hp,hl',mul_div_cancel₀ _ (load_pos h.pos hC _ _).ne']
  · have he : ¬∃ v : Width × Index A B b, Prod.map id Subtype.val v = (u.width,y) := by
      rintro ⟨⟨v,z⟩,hz⟩
      have hz' : z.val = y := congrArg Prod.snd hz
      exact hl (hy.mp (hz' ▸ z.property.1))
    rw [out,Function.extend_apply' _ _ _ he,reference,ite_eq_right hl]
    exact mul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
