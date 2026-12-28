module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Core

/-! Use zero-time schemes at the dyadic widths in the common
physical frame, retaining an arbitrary additional requirement on
the lattice boards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask Operator actual Total)
open Disk.Cone (Tests Entries Reads Member Acts Realizes Separates)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {P : Fiber} [CompleteSpace P.E]

open Delete.Exterior (Motion)
open Positive.Cross (Requirement)
open Cross.Ratio (frame)

variable {u : Ultrafilter ι} {N : ι → ℕ}
  {F : Frame P (u : Filter ι)} {G : Motion P} {χ : P.Charge}
  {o : P.E} {X : P.E →L[ℝ] P.E} {R : Requirement P (u : Filter ι) N}

structure Trials (F : Frame P (u : Filter ι)) where
  state : ℕ → ι → State
  vacuum : ∀ i, state 0 i = origin
  member : ∀ k, Member F (state k)

theorem column_of_scheme (hn : Tendsto N (u : Filter ι) atTop)
    (hb : ∀ᶠ j : ℕ in atTop, ∃
      (b : Scheme u N (Axial.width_pos j) (frame F G (Axial.width j)) χ o X)
      (v : Trials (frame F G (Axial.width j))),
      R j ((b.lattice v.state v.vacuum v.member hn).table hn (Axial.width_pos j)).board
        (G.terminal 1)) :
    Cross.Model.Column F G o χ R hn X := by
  filter_upwards [hb] with j hj
  obtain ⟨b,v,hr⟩ := hj
  exact ⟨b.lattice v.state v.vacuum v.member hn,rfl,b.origin_limit,rfl,hr⟩

theorem column_of_plain (hn : Tendsto N (u : Filter ι) atTop)
    (hb : ∀ᶠ j : ℕ in atTop,
      ∃ b : Scheme u N (Axial.width_pos j) (frame F G (Axial.width j)) χ o X,
      R j ((b.plain hn).table hn (Axial.width_pos j)).board (G.terminal 1)) :
    Cross.Model.Column F G o χ R hn X := by
  filter_upwards [hb] with j hj
  obtain ⟨b,hr⟩ := hj
  exact ⟨b.plain hn,rfl,b.origin_limit,rfl,hr⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
