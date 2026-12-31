module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Info
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Price
import Mathlib.Tactic.Linarith

/-! The common price of one pair. The one-sided estimate
requires no lower bound on the distance between endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Filter Real Set
open Latitude (widths belt)
open UniqueCFT.Modular.Inclusion (Ground)

def Fund (F : Readout) (t : ℝ × ℝ → ℝ) (C β w l D : ℝ) :=
  ∀ g X Y, All C β w l g X Y → Labels t w g X Y →
    Low D (expense F X Y) ∧ (Broad g → Bounds D (expense F X Y))

def Ceiling {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (C β w l B : ℝ) :=
  ∀ g X Y, All C β w l g X Y → Labels t w g X Y → Broad g →
    Upper B (charge G x (last w g X) (last w g Y))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ} {F : Readout} {C β w l A B D : ℝ}

theorem Fund.mono (h : Fund F t C β w l A) (ha : A ≤ D) : Fund F t C β w l D :=
  fun g X Y he hn =>
    ⟨(h g X Y he hn).1.weaken ha,fun hb => ((h g X Y he hn).2 hb).weaken ha⟩

theorem pay (N : Edge.Network G) (hp : Edge.Paid G 50000 w) (hs : Slice.Separated G x t)
    (hc : Payment C w l A (Slice.entropy G x t) t) (ha : Ceiling G x t C β w l B)
    (hb : 0 ≤ B) :
    Fund (Slice.entropy G x t) t C β w l (w^((5:ℝ)/4)+B+16*A) := by
  intro g X Y he hn
  have hh := hc.cost he hn
  refine ⟨((he.clip_low hn N hp hs).add_cost hh).weaken (by linarith only [hb]),?_⟩
  intro hm
  exact ((he.clip_bound hn N hp hs (ha g X Y he hn hm)).add hh).congr fun _ _ =>
    by unfold residual; linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
