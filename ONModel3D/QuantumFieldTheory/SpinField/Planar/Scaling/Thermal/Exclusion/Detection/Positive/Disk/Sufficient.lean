module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cover

/-! Magnetic generation on the vacuum and a strictly positive
projected reference suffice for conditional approximation. The
hypotheses are common to all realizable physical contractions. -/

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
open Split (Mask)
open Disk.Cone (Realizes Member Separates)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {P : Fiber} {F : Frame P (u : Filter ι)}

open Mixing (PositivePlane)
open Split (actual Operator)
open Disk.Cone (Acts)

variable [CompleteSpace P.E] {χ : P.Charge} {r : P.E}

theorem Generates.covers (hg : Generates F S)
    (hn : Tendsto d (u : Filter ι) atTop)
    (hp : PositivePlane F) (ho : Mixing.Order P χ)
    (h₀ : Member F (fun _ => origin)) (hi : Invariant F S hd)
    (hs : Separates P r)
    (hr : Realizes F (fun i => (column (S i)).reference (hd i)) r) :
    Covers F S hd := by
  obtain ⟨x,hx⟩ := h₀
  have hc := Disk.Cone.contiguous hp ho hs hr hx
  exact (hg.represents ⟨_,hr⟩).covers hi (Domination.equivalent.mp
    (hc.controls hn (hx.norm.eventually_le_const (lt_add_one _))))

theorem Generates.discretizes {Y : ∀ i, Operator (S i)} {A : P.E →L[ℝ] P.E}
    (hg : Generates F S) (hn : Tendsto d (u : Filter ι) atTop)
    (hp : PositivePlane F) (ho : Mixing.Order P χ)
    (h₀ : Member F (fun _ => origin)) (hi : Invariant F S hd)
    (hs : Separates P r)
    (hr : Realizes F (fun i => (column (S i)).reference (hd i)) r)
    (ha : Acts F (fun i => actual (hd i) (Y i)) A) :
    Discretizes F hd Y :=
  (hg.covers hn hp ho h₀ hi hs hr).discretizes ⟨_,hr⟩ ha

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
