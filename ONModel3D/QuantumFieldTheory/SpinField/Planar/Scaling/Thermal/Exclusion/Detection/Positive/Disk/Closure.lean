module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Physical

/-! Physical lattice representatives are closed under linear
combinations and arbitrarily accurate approximation in norm. -/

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

open Positive.Cross (Frame)
open Cross.Plane (State)
open Selection.Threshold (Fiber)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {F : Frame P l}
  {v w : ι → State} {x y : P.E}

theorem Realizes.add (hv : Realizes F v x) (hw : Realizes F w y) :
    Realizes F (fun i => v i + w i) (x+y) := by
  have he := Filter.Tendsto.add hv hw
  rw [zero_add] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he
  rw [map_add,map_add]
  exact dist_add_add_le ..

theorem Realizes.scale (hv : Realizes F v x) (a : ℝ) :
    Realizes F (fun i => a • v i) (a • x) := by
  have he := Filter.Tendsto.const_mul ‖a‖ hv
  rw [mul_zero] at he
  refine he.congr fun i => ?_
  rw [map_smul,map_smul,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]

theorem Member.add (hv : Member F v) (hw : Member F w) :
    Member F (fun i => v i + w i) := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hw
  exact ⟨x+y,hx.add hy⟩

theorem Member.scale (hv : Member F v) (a : ℝ) : Member F (fun i => a • v i) := by
  obtain ⟨x,hx⟩ := hv
  exact ⟨_,hx.scale a⟩

theorem Member.bounded (hv : Member F v) :
    ∃ B ≥ (0:ℝ), ∀ᶠ i in l, ‖v i‖ ≤ B := by
  obtain ⟨x,hx⟩ := hv
  refine ⟨‖x‖+1,by positivity,?_⟩
  exact (hx.norm.eventually_le_const (lt_add_one _)).mono fun i hi =>
    (Cross.Plane.embed.norm_map (v i)).symm.trans_le hi

theorem member_of_approx [CompleteSpace P.E] {u : Ultrafilter ι}
    {C : Frame P (u : Filter ι)}
    (h : ∀ ε > (0:ℝ), ∃ w : ι → State, Member C w ∧
      ∀ᶠ i in u, dist (v i) (w i) ≤ ε) : Member C v := by
  have ha : Mixing.Approximable C (fun i => Cross.Plane.embed (v i)) := by
    intro ε hε
    obtain ⟨w,⟨x,hx⟩,hw⟩ := h _ (half_pos hε)
    refine ⟨x,?_⟩
    unfold Realizes at hx
    filter_upwards [hw,hx.eventually_le_const (half_pos hε)] with i hi hj
    refine (dist_triangle _ (Cross.Plane.embed (w i)) _).trans ?_
    rw [Cross.Plane.embed.dist_map]
    exact (add_le_add hi hj).trans_eq (add_halves ε)
  obtain ⟨x,hx⟩ := ha 1 zero_lt_one
  have hb : ∀ᶠ i in u, ‖Cross.Plane.embed (v i)‖ ≤ (‖x‖+1) + 1 := by
    filter_upwards [hx,(C.norm x).eventually_le_const (lt_add_one _)] with i hi hj
    rw [dist_eq_norm] at hi
    exact (norm_le_insert' _ (C.lift i x)).trans (add_le_add hj hi)
  obtain ⟨z,_,hz⟩ := Mixing.project C (by positivity) hb
  exact ⟨z,hz.strong ha⟩

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
