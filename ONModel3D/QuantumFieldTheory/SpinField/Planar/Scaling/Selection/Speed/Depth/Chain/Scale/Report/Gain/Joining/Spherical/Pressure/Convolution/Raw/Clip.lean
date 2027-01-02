module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Actual

/-! Clip the exchangeable kernel on the chosen mesh. No positive field
law or reflection-positivity hypothesis enters the evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Mixed.Magnetic.Raw (globalAt)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l book η C A Δ)
    {I : Type} {u : I → Atlas.Space} {t : Finset I} {B : ℝ}

def cutoff (M : Model F) (u : I → Atlas.Space) (s : ℝ) (t : Finset I) (g : Graph) :=
  if M.Valid u s t g then globalAt p M g / M.price s g else 0

set_option maxHeartbeats 580000 in
theorem measurable_cutoff (M : Model F) (u : I → Atlas.Space) (s : ℝ) (t : Finset I) :
    Measurable (cutoff p M u s t) := by
  have h : Measurable (globalAt p M) := by
    unfold globalAt Grade.Raw.L
    exact Mixed.Borel.Raw.actual (X := Graph) (z := Graph.chosen M.guard F.ratio.val)
      (g := fun g => g) p.exchangeable p.continuous book p.D F
      (Graph.measurable_chosen M.guard F.ratio.val) measurable_id
  exact Measurable.ite (M.measurable_valid u s t) (h.div (M.measurable_price s)) measurable_const

variable {p}

def Priced (p : Grade.Raw l book η C A Δ) (M : Model F)
    (u : I → Atlas.Space) (s : ℝ) (t : Finset I) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ g, M.Valid u s t g → |globalAt p M g| ≤ B * M.price s g

namespace Priced

variable (h : Priced p M u s t B)

include h in
theorem bound (g : Graph) : ‖cutoff p M u s t g‖ ≤ B := by
  rw [Real.norm_eq_abs,cutoff]
  split
  next hg =>
    rw [abs_div,abs_of_pos (M.price_pos _ _),div_le_iff₀ (M.price_pos _ _)]
    exact h.2 g hg
  exact (abs_zero.le.trans h.1)

def table (h : Priced p M u s t B) : Table.Map Graph :=
  Table.ofBound _ (measurable_cutoff p M u s t) B h.bound

theorem norm : ‖h.table‖ ≤ B := (Table.norm_le h.1).mpr h.bound

theorem raw (g : Graph) :
    N.eval _ (M.raw s g) h.table = if M.Valid u s t g then globalAt p M g else 0 := by
  rw [Model.raw,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,table,Table.ofBound_apply,
    cutoff]
  split
  · exact mul_div_cancel₀ _ (M.price_pos _ _).ne'
  exact mul_zero _

theorem actual {g : Graph} (hg : M.Valid u s t g) :
    N.eval _ (M.raw s g) h.table = globalAt p M g := (h.raw g).trans (ite_eq_left hg)

theorem symmetric (hf : Fit F) (hs : M.radius*s ≤ 1) : Symmetric M s h.table := by
  intro g f he
  obtain ⟨e,hw⟩ := reorder_of_inventory he
  have h₁ i := congrArg Prod.fst (hw i)
  have h₂ i := congrArg Prod.snd (hw i)
  by_cases hg : M.Valid u s t g
  · have hv := Graph.valid_perm e h₁ h₂ hg
    rw [h.actual hg,h.actual hv]
    exact Mixed.Magnetic.Raw.globalAt_perm e h₁ h₂ p hf hg hs
  have hn : ¬ M.Valid u s t f := by
    intro h'
    obtain ⟨e',hw'⟩ := reorder_of_inventory he.symm
    exact hg (Graph.valid_perm e' (fun i => congrArg Prod.fst (hw' i))
      (fun i => congrArg Prod.snd (hw' i)) h')
  rw [h.raw,h.raw,ite_eq_right hg,ite_eq_right hn]

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw
end
