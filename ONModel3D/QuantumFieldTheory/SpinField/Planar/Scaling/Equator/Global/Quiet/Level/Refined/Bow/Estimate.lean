module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.Schedule

/-! At one table sequence, compare every recorded arc increment
with the change of the two concentric cap values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open UniqueCFT.Modular.Inclusion (Ground)
open Bow.Assembly (Hinges)
open Bow.Contact (Target)

def Priced (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (x : H) (u : ℝ → ℝ),
      Edge.Network G → Edge.Wings G → Slice.Separated G x t →
      Terminal.Estimate (Slice.entropy G x t) t → Fan.ArcPrice G x t →
      Congruence.Law (Slice.entropy G x t) t → Congruence.Leg (Slice.entropy G x t) t →
      Centered (Slice.entropy G x t) t u →
      Terminal.Links (Slice.entropy G x t) t → Terminal.Leaves (Slice.entropy G x t) t →
        Fan.Schedule (Slice.entropy G x t) u

theorem schedule_of (h : Target) (hh : Hinges) : Requires Priced := by
  have h₁ := Assembly.register (Assembly.nodes h) (Assembly.endpoints h) hh
  refine (h₁.and Series.chosen).mono ?_
  intro t hs H _ _ _ G x u N hw hS hc ha hL hl hu hlink hleaf
  exact Series.schedule hs.2 hL hl hu hlink hleaf
    (hs.1.rate (Clip.available N hw hS hc ha (by norm_num [Assembly.cost])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
