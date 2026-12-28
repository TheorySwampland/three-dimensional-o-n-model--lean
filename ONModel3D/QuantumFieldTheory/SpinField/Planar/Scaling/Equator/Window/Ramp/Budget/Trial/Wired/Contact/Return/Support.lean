module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Tilt

/-! After the wall is fixed at angle zero every surviving bond
belongs to just one of the two independent regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return

open MeasureTheory Filter
open StatisticalMechanics hiding field
open PhaseDiagram
open LayerBridge.Twist (pinned pinned_pos scale_pos fixAngles cut)
open FixedCenter.Large.Plane (charge charge_edge charge_site)
open Thermal.Ring.Patch (field fixed magnet)
open Thermal.Length.Weak (tilt tilt_eq tilt_continuous tilt_pos)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S W : Finset V) {t : ℝ}

def double (x : V) : XY.Charge V := (XY.evaluation x * XY.evaluation x)⁻¹

variable {U : Finset V} {x j : V}

omit [Fintype V] in
private theorem inside (z w : V → Circle) (he : ∀ i ∈ U \ W, z i = w i)
    (i : V) (hi : i ∈ U) : fixAngles W 1 z i = fixAngles W 1 w i := by
  by_cases hm : i ∈ W
  · simp [fixAngles, hm]
  · simp [fixAngles, hm, he i (Finset.mem_sdiff.mpr ⟨hi,hm⟩)]

private theorem outside (z w : V → Circle) (he : ∀ i ∈ (U \ W)ᶜ, z i = w i)
    (i : V) (hi : i ∉ U \ W) : fixAngles W 1 z i = fixAngles W 1 w i := by
  simp only [fixAngles, he i (Finset.mem_compl.mpr hi)]

omit [Fintype E] in
private theorem charge_split
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W))
    (e : E ⊕ V) : Reads (U \ W) (cut W (charge g.left g.right e)) ∨
      Reads (U \ W)ᶜ (cut W (charge g.left g.right e)) := by
  cases e with
  | inl e =>
    rcases hcut e with h|h
    · exact .inl fun z w he =>
        congrArg₂ (· / ·) (inside W z w he _ h.1) (inside W z w he _ h.2)
    · exact .inr fun z w he =>
        congrArg₂ (· / ·) (outside W z w he _ h.1) (outside W z w he _ h.2)
  | inr i =>
    by_cases hi : i ∈ U
    · exact .inl fun z w he => inside W z w he i hi
    · exact .inr fun z w he => outside W z w he i fun h => hi (Finset.mem_sdiff.mp h).1

theorem factor (t : ℝ) (hj : j ∈ U \ W) (hx : x ∉ U)
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W)) :
    score g S W t (XY.evaluation j * double x) =
      score g S W t (XY.evaluation j) * score g S W t (double x) := by
  have hp : Reads (U \ W) (cut W (XY.evaluation j)) :=
    fun z w he => inside W z w he j (Finset.mem_sdiff.mp hj).1
  have hr : Reads (U \ W)ᶜ (cut W (double x)) := by
    intro z w he
    exact congrArg (fun a : Circle => (a*a)⁻¹)
      (outside W z w he x fun h => hx (Finset.mem_sdiff.mp h).1)
  simp only [score_eq]
  rw [show cut W (XY.evaluation j * double x) = cut W (XY.evaluation j) * cut W (double x) from
    ContinuousMonoidHom.ext (fun _ => rfl)]
  exact separate _ _ (charge_split g W hcut) hp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
end
