module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Response

/-! The comparison trial with no selected prices has a single source coefficient. Its reverse expansion recovers the entire original reading, including the vacuum contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset MeasureTheory
open Network Network.Flow
open Activation.Record (Reading)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W]
    {F : Frame κ} {η θ : Wide} {X : Finset Site} {C t v : ℝ}
    {M : Activation.Record F W η θ C X} {sites : W → Finset Site}
    {hs : Measurable sites} {R : Reading W} {x : ℕ → N W}

theorem vacant_trial (h : M.Account x sites hs R t)
    (hx : ∀ i, x (i+1) = 0) (h₀ : N.eval _ (x 0) (R θ 0) = v) :
    (v:ℂ) = Translation.Reversal.evaluate (t:ℂ) (M.readPanel x sites hs R t) X := by
  refine (M.restore_all x sites hs R t h.confined h.natural h.scaled h.velocity h.summed
    (z := (v:ℂ)) ?_).apply
  have he (n : ℕ) : M.evaluate R n 0 0 (M.physical x t n n 0 0) =
      if n = 0 then v else 0 := by
    change N.eval W (M.physical x t n n 0 0) (R (Acceleration.Start.width _ _ 0) 0) = _
    simp only [Acceleration.Start.width_zero,Activation.Record.physical,
      Activation.Record.history,map_smul,_root_.smul_apply,smul_eq_mul]
    cases n with
    | zero => simp [h₀]
    | succ n => simp [hx]
  exact (hasSum_ite_eq' 0 (v:ℂ)).congr_fun fun i => by
    rw [he]
    by_cases hi : i = 0
    · simp [hi]
    simp [hi,Ne.symm hi]

theorem vacant_ratio {f g : Finset Site → ℂ}
    (hf : (v:ℂ) = Translation.Reversal.evaluate (t:ℂ) f X)
    (hg : 1 = Translation.Reversal.evaluate (t:ℂ) g X) :
    v = (Translation.Reversal.evaluate (t:ℂ) f X / Translation.Reversal.evaluate (t:ℂ) g X).re := by
  rw [← hf,← hg,div_one,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
