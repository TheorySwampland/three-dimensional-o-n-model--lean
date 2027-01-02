module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Scale
import Mathlib.Tactic.Ring

/-! Push the common chart to the physical graph algebra at the original
price. All activation labels disappear through the same normal map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Surface

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Shield.Frontier.Letter.Activation.Record.Arc.Surface
  (State charge charge_pos relax relax_measurable relax_le price_loss)
variable {I Z : Type} {n : ℕ} {η : Wide}

def lower (h : M.loss ≤ η.val) : Wide := ⟨M.loss,M.loss_pos.le,h.trans η.le_one⟩

def erase (M : Model F) (n : ℕ) (η : Wide) (h : M.loss ≤ η.val) :
    N (State I Z M n) →L[ℝ] N Graph :=
  N.push (fun w => w.2.val) (relax (lower h) η)
    (measurable_subtypeVal.comp measurable_snd) (relax_measurable _ _)
    zero_le_one (relax_le _ _)

variable (h : M.loss ≤ η.val)

theorem erase_bound : ‖erase (I := I) (Z := Z) M n η h‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem erase_pulls : Pulls (erase (I := I) (Z := Z) M n η h) :=
  fun T => ⟨N.pull (fun w : State I Z M n => w.2.val) (relax (lower h) η)
    (measurable_subtypeVal.comp measurable_snd) (relax_measurable _ _)
    zero_le_one (relax_le _ _) T,fun _ => rfl⟩

theorem adjusted (w : State I Z M n) :
    charge η w * relax (lower h) η w = M.price (1/(n:ℝ)) w.2.val := by
  rw [← price_loss (a := lower h) (M := M) rfl]
  unfold charge relax
  rw [max_eq_right (sub_nonneg.mpr (show (lower h).val ≤ η.val from h))]
  unfold Shield.Frontier.Letter.Activation.Record.Arc.Surface.price
  rw [mul_assoc _ (Real.exp _),← Real.exp_add]
  congr 2
  ring

theorem erase_raw (w : State I Z M n) :
    erase M n η h (charge η w • N.dirac w) = M.raw (1/(n:ℝ)) w.2.val := by
  rw [map_smul,erase,N.push_dirac,smul_smul,adjusted]
  rfl

theorem erase_atom (w : State I Z M n) :
    erase M n η h (N.dirac w) =
      (M.price (1/(n:ℝ)) w.2.val / charge η w) • N.dirac w.2.val := by
  rw [erase,N.push_dirac,← adjusted h w,mul_div_cancel_left₀ _ (charge_pos η w).ne']

open Mixed.Magnetic.Raw (globalAt)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {θ : Wide} {C A Δ B : ℝ} {p : Grade.Raw l book θ C A Δ}
    (c : Priced p M (Atlas.Cell.center (n := n)) (1/(n:ℝ)) univ B)

theorem evaluate (T : Table.Map (State I Z M n))
    (he : ∀ w, charge η w * T w = globalAt p M w.2.val)
    (μ : N (State I Z M n)) :
    N.eval _ μ T = N.eval _ (erase M n η h μ) c.table := by
  obtain ⟨U,hU⟩ := erase_pulls (I := I) (Z := Z) (n := n) h c.table
  change ∀ x, N.eval _ (erase M n η h x) c.table = N.eval _ x U at hU
  rw [hU]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  apply mul_left_cancel₀ (charge_pos η w).ne'
  have hw := hU (charge η w • N.dirac w)
  rw [erase_raw,c.actual w.2.property,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hw
  exact (he w).trans hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Surface
end
