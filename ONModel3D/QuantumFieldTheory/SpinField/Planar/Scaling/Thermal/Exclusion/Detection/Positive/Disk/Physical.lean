module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Angular

/-! A strictly positive physical reference gives cyclicity on every
moving lattice collar in a common zero-time frame. -/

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

namespace Cone

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Mixing (PositivePlane)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
  {v w : ι → State} {F : Frame P l} {x y : P.E}

/-- Lattice states in the specified zero-time frame. -/
def Realizes (F : Frame P l) (v : ι → State) (x : P.E) : Prop :=
  Tendsto (fun i => dist (Cross.Plane.embed (v i)) (F.lift i x)) l (𝓝 0)

def Member (F : Frame P l) (v : ι → State) : Prop := ∃ x, Realizes F v x

theorem Realizes.norm (hv : Realizes F v x) :
    Tendsto (fun i => ‖Cross.Plane.embed (v i)‖) l (𝓝 ‖x‖) := by
  refine (F.norm x).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hv)
  rw [dist_comm,Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

theorem Realizes.pair (hv : Realizes F v x) (hw : Realizes F w y) :
    Tendsto (fun i => ⟪v i,w i⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) := by
  have h₁ := Cross.inner_move (F.product x y) hv (F.norm y)
  have h₂ : Tendsto (fun i => ⟪F.lift i y,Cross.Plane.embed (v i)⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) :=
    h₁.congr fun _ => real_inner_comm ..
  exact (Cross.inner_move h₂ hw hv.norm).congr fun i => by
    rw [Cross.Plane.embed.inner_map_map,real_inner_comm]

variable {u : Ultrafilter ι} {A : Frame P (u : Filter ι)} {r : P.E}
  {d : ι → ℕ} (S : ∀ i, Split.Mask (d i)) (hd : ∀ i, 1 ≤ d i)

theorem controls [CompleteSpace P.E] (hn : Tendsto d (u : Filter ι) atTop)
    (hc : PositivePlane A) (ho : Mixing.Order P χ)
    (hr : Separates P r) (hw : Realizes A w r) (hv : Member A v) :
    Domination.Controls (u : Filter ι)
      (fun i => Split.rim (S i) (hd i) (w i)) (fun i => Split.rim (S i) (hd i) (v i)) := by
  obtain ⟨z,hz⟩ := hv
  exact Split.controls S hd ((contiguous hc ho hr hw hz).controls hn
    (hz.norm.eventually_le_const (lt_add_one _)))

theorem cyclic [CompleteSpace P.E] (hn : Tendsto d (u : Filter ι) atTop)
    (hc : PositivePlane A) (ho : Mixing.Order P χ)
    (hr : Separates P r) (hw : Realizes A w r) (hv : Member A v) :
    Collar.Cyclic (u : Filter ι)
      (fun i => Split.rim (S i) (hd i) (w i)) (fun i => Split.rim (S i) (hd i) (v i)) :=
  Domination.equivalent.mp (controls S hd hn hc ho hr hw hv)

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
