module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Real

/-! Instantiate the child array using the physical translations.
No inverse or flag depends on the number of children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

open QFTInfra.Foundation (Point)
open Network.Flow Network.Flow.Slot Calibration.High

section

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {m : Panel h p H U} {b K : ℝ} {J : U →L[ℝ] Mass F u}

local notation "E" => Mass F u

theorem bundle {I : Type} [Fintype I] (g : I → E →L[ℝ] E)
    (hc : (Fintype.card I:ℝ) = b^3) (hn : ∀ i, ‖g i‖ ≤ K)
    (hJ : ∀ y, m.Q (J y) = y) (hb : ‖J‖ ≤ K)
    (W : ℕ → Submodule ℝ U) (h₀ : W 0 = ⊤) (hN : W (Module.finrank ℝ U) = ⊥)
    (he : ∀ i j, ∀ x ∈ W j, x - m.Q (g i (packet m x)) ∈ W (j+1)) :
    ∃ a : Child m I b K (Module.finrank ℝ U),
      a.J = J ∧ ∀ n x, a.step n x = ∑ i, g i (m.lift n x) := by
  let a : Child m I b K (Module.finrank ℝ U) :=
    ⟨hc,g,hn,J,hJ,hb,W,h₀,hN,fun i j _ => he i j⟩
  exact ⟨a,rfl,a.step_apply⟩

end

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open scoped RealInnerProductSpace

variable {m} {l : ℕ} {r K b : ℝ} {J : U →L[ℝ] Mass F u}

def lifted (l : ℕ) (r : ℝ) (n : ℕ) (x : E) : E :=
  ∑ i : Grid l, move (position r i) (m.lift n x)

set_option maxHeartbeats 400000 in
theorem actual (flag : ∃ W : ℕ → Submodule ℝ U, W 0 = ⊤ ∧
    W (Module.finrank ℝ U) = ⊥ ∧
    ∀ z : Point 2, ‖z‖ ≤ 1/6 → ∀ j, ∀ x ∈ W j, x - read m z x ∈ W (j+1))
    (hw : (width l:ℝ) = b) (hr : |r| ≤ 1/6)
    (hJ : ∀ y, m.Q (J y) = y) (hK : 1 ≤ K) (hb : ‖J‖ ≤ K) :
    ∃ a : Child m (Grid l) b K (Module.finrank ℝ U),
      a.J = J ∧ ∀ n x, a.step n x = lifted (m := m) l r n x := by
  obtain ⟨W,h₀,hN,hW⟩ := flag
  have hc : (Fintype.card (Grid l):ℝ) = b^3 := by
    rw [show Fintype.card (Grid l) = (width l)^3 from
      (Fintype.card_coe (box l)).trans (card_box l),Nat.cast_pow,hw]
  unfold lifted
  refine bundle (m := m) (I := Grid l) (J := J) (b := b) (K := K) (fun i : Grid l => move (F := F) (u := u) (position r i)) hc
    (fun i => (norm_le (F := F) (u := u) (position r i)).trans hK) hJ hb W h₀ hN ?_
  intro i j x hx
  have he := hW (position r i) (position_le hr i) j x hx
  simp only [read,ContinuousLinearMap.comp_apply] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
