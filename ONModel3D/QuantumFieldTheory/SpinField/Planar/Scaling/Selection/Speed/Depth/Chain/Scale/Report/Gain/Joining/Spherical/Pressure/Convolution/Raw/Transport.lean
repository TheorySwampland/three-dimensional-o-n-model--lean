module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Letter

/-! The actual fine-mesh chart can be evaluated at the common terminal
cutoff. The normal push, repricing and real quotient use the same graph. -/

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

open Mixed.Magnetic.Raw (globalAt)
open Atlas (Cell)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {θ : Wide} {C A Δ B : ℝ} {p : Grade.Raw l book θ C A Δ}
    {m b : ℕ} (h : M.loss ≤ η.val)
    (c : Priced p M (Cell.center (n := m)) (1/(m:ℝ)) univ B)
    (ht : Symmetric M (1/(m:ℝ)) c.table)

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "r₀" => (1/(m:ℝ))

theorem evaluate_lift (w : Grid.Reading.Window M m n b) (hn : 0 < n) (hb : 0 < n*b)
    (T : Table.Map (State I Z M (n*b)))
    (he : ∀ y, charge η y * T y = globalAt p M y.2.val)
    (μ : N (State I Z M (n*b))) :
    N.eval _ μ T =
      read M (r₀) c.table ht (lift M (Grid.Reading.step_pos hb) (r₀) (erase M (n*b) η h μ)) := by
  let P := reprice M (Grid.Reading.step_pos hb) (r₀)
  change _ = N.eval _ (P (erase M (n*b) η h μ)) c.table
  obtain ⟨U,hU⟩ := ((reprice_pull M (Grid.Reading.step_pos hb) (r₀)).comp
    (erase_pulls (I := I) (Z := Z) (n := n*b) h)) c.table
  change ∀ y, N.eval _ (P (erase M (n*b) η h y)) c.table = N.eval _ y U at hU
  rw [hU]
  refine congrArg (N.eval _ μ) (Table.ext fun y => ?_)
  apply mul_left_cancel₀ (charge_pos η y).ne'
  have hy := hU (charge η y • N.dirac y)
  rw [erase_raw,show P (M.raw σ y.2.val) = M.raw (r₀) y.2.val from reprice_raw ..,
    c.actual (w.cover hn y.2.property),map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hy
  exact (he y).trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Surface
end
