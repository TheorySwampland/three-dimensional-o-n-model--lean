module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain the true full-volume price on the joint arm domain directly from the broad moment theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

open Reference WordJet TreeJet

variable {m d N : ℕ} {l : Filter ℕ} {A X : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Channel (width m) A} {E : ℤ → Expansion ℕ A X} {T : ℕ → ℕ}

set_option maxHeartbeats 1450000

theorem broad (h : Production l T K E) (hd : TreeJet.Layout.budget m N ≤ d) (k : ℕ) :
    ∃ M > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T, ∀ hE : Baseline E z.1 (-(z.2:ℤ)),
      ∀ x : X, ‖x‖ ≤ 1 →
      (table hE (Relay.Layout.domain m z.2) x).price (Kernel.reveal id) k 2 ≤ exp (M*z.2) := by
  obtain ⟨M,hM,hb⟩ := h.broad k 2 d
  refine ⟨M,hM,?_⟩
  filter_upwards [later_iff.mpr hb] with z hz hE x hx
  rw [table_price]
  exact hz x hx _ (Relay.Layout.domain_bound hd) _ (Kernel.reveal id).privateLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
