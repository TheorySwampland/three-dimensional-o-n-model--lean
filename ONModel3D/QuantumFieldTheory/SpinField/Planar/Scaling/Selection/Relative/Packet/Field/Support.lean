module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Linarith

/-! All probability changes in the tagged kernel use a common
strict subcell. The gap is chosen before the side length, fine
gain, and normalizing factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Critical QFTInfra.Foundation
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d : ℝ} {g : J → RealTest}

omit [Fintype J] in
theorem buffer (h : Tag.Fits ν ε f R e d) (hψ : Pack.Probe μ ψ)
    (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧ ∀ k x, b < ‖x‖ → Stair.bundle (Tag.menu ψ f) g k x = 0 := by
  have hs : IsClosed (⋃ j, tsupport ⇑(f j)) :=
    isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  obtain ⟨u,hu,hs⟩ := exists_lt_subset_ball hs (Set.iUnion_subset h.strict)
  refine ⟨max (3/8) u,lt_max_of_lt_left (by norm_num),max_lt (by norm_num) hu,?_⟩
  rintro (⟨(_|j),i⟩|⟨j,i⟩) x hx
  · exact hψ.margin x (le_of_lt ((lt_max_of_lt_left (by norm_num : (1:ℝ)/4 < 3/8)).trans hx))
  · change f j x = 0
    by_contra he
    have hv := hs (Set.mem_iUnion.mpr ⟨j,subset_tsupport _ he⟩)
    rw [Metric.mem_ball,dist_zero_right] at hv
    exact (not_lt.mpr (le_max_right _ _)) (hx.trans hv)
  exact hg j x ((le_max_left _ _).trans_lt hx)

theorem margin (h : Tag.Fits ν ε f R e d) (hψ : Pack.Probe μ ψ)
    (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ ∀ᶠ m : ℕ in atTop, ∀ freq z t : ℝ,
      Margin (Omit.channel ψ f R e freq g m z t) a := by
  obtain ⟨b,hb,hb',hs⟩ := buffer h hψ hg
  obtain ⟨a,ha,ha'⟩ := exists_between hb'
  refine ⟨a,hb.trans ha,ha',?_⟩
  have hw : Tendsto (fun m => (width m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ width m by unfold width; omega) tendsto_id)
  filter_upwards [hw.eventually_ge_atTop ((1/2)/(a-b))] with m hm freq z t
  have hv := (div_le_iff₀ (sub_pos.mpr ha)).mp hm
  intro w y hwy
  dsimp only [Omit.channel] at hwy ⊢
  unfold Recovery.Letter.Restart.Mask.update Draw.step Draw.signals Draw.reading Draw.sample
  refine congrArg _ (funext fun k => Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x.val = 0
  · simp only [Recovery.Letter.Restart.Mask.coefficient,Recovery.Letter.Restart.Mask.weight,
      hx,ite_true,zero_mul]
  by_cases he : ‖x.val‖ + 1/2 ≤ (width m:ℝ)*a
  · simp only [Omit.pad,dite_eq_right hx]
    rw [hwy ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩ he]
  have ht : b < ‖Stair.point m x.val‖ := by
    rw [Stair.norm_point,lt_div_iff₀ (Nat.cast_pos.mpr (width_pos _))]
    linarith only [hv,he]
  simp only [Recovery.Letter.Restart.Mask.coefficient,Recovery.Letter.Restart.Mask.weight,
    ite_eq_right hx,Stair.coefficient,Stair.stencil,hs k _ ht,zero_div,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
