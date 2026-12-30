module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Tone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One linear price pays for the size and signed mass of the scalar
assemblies after normalization by the table weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Asymptotics Finset Meet Meet.Weight
open Network Real
open scoped Topology

variable {κ : Type} [Fintype κ]
    {a₁ a₂ b₁ b₂ : ℝ} (Δ : ℝ) (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ)
    (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ) {F : Flow.Frame κ} {β : ℝ}

abbrev form (t : F.Tone) := Flow.form (Flow.kinds t.val.val)

abbrev Slot (t : F.Tone) := Cut.Slot (Cut.Atom (form t)) (Cut.Key (form t) κ)

def program (t : F.Tone) :=
  (Cut.scheme Δ c d (form t)).program F.protect F.ratio.val (Tree.drawing t.val.val)

def assemble (β : ℝ) (t : F.Tone) (U : Slot t → Graph.Slot) : Graph.Assembly ℝ :=
  (program Δ c d t).assembly U (Layer.load F β t)⁻¹

omit [Fintype κ] in
theorem endpoints (t : F.Tone) : (t.val.val.1 : ℝ) ≤ F.size t := by
  let x := t.val.val.2
  have hg : 0 ≤ Flow.gaps x (Flow.breadth F.ratio.val x) := Volume.nonneg _ _ _
  have hm : 0 ≤ (Flow.count x : ℝ) := Nat.cast_nonneg _
  change _ ≤ Flow.expense F.ratio.val x
  rw [Flow.expense,Fintype.card_fin]
  linarith only [hm,mul_nonneg (Flow.gapRate_pos F.ratio.val).le hg]

theorem price (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    (hC : 1 ≤ F.cost) (hβ : 0 ≤ β) :
    ∃ L ≥ (0:ℝ), ∀ (t : F.Tone) (U : Slot t → Graph.Slot) (K R : ℝ), F.size t ≤ R →
      (∀ i, ∀ v ∈ (program Δ c d t).factors i, Graph.Charge (U v) K (Cut.length v)) →
      Graph.Count (assemble Δ c d β t U) K (L * R) := by
  obtain ⟨m,H,h⟩ := Cut.scheme_bound Δ c d
  let D := Cut.Wall.fee κ H
  have hD : 1 ≤ D := Cut.Wall.fee_ge _ _
  let p := |log (Flow.markPrice F.ratio.val)|
  let L := max (2 + (Cut.Wall.size m : ℝ)) (p + log D)
  have hL : 0 ≤ L := (show 0 ≤ 2 + (Cut.Wall.size m : ℝ) by positivity).trans (le_max_left _ _)
  refine ⟨L,hL,fun t U K R hR hu => ?_⟩
  have hv : Diagram.Valid F.protect F.ratio.val (Tree.drawing t.val.val) :=
    Flow.valid_draw hA.le (one_le_pow₀ F.period_gt.le) hB (fun _ => rfl) t.val.property.1
  have hh := (h _).program hv hA hB
  have ha : 1 ≤ F.size t := Flow.expense_nonneg _ _
  have hb : F.size t ≤ R := hR
  have hc := Layer.count_le t
  apply Cut.Program.count _ _ hh hu
  · rw [Flow.endpoints_form,Flow.marks_form,Nat.cast_add,Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul (le_max_left _ _) hb (F.size_nonneg t) hL)
    have h₁ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (Cut.Wall.size m))
    change (t.val.val.1 : ℝ) + Flow.count t.val.val.2 * (Cut.Wall.size m : ℝ) + 1 ≤ _
    linarith only [ha,h₁,endpoints t]
  · rw [Flow.marks_form,abs_of_pos (inv_pos.mpr (Layer.load_pos F β t))]
    change _ * D ^ Flow.count t.val.val.2 ≤ _
    refine (mul_le_mul_of_nonneg_right (Layer.inverse_bound hC hβ t)
      (pow_nonneg (zero_le_one.trans hD) _)).trans ?_
    rw [← exp_log (pow_pos (zero_lt_one.trans_le hD) _),log_pow,← exp_add,exp_le_exp]
    refine le_trans ?_ (mul_le_mul (le_max_right _ _) hb (F.size_nonneg t) hL)
    rw [add_mul,mul_comm (log D)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (log_nonneg hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
