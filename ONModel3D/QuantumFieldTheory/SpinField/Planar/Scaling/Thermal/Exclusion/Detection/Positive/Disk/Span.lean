module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Constant

/-! The physical vectors admitting angular approximations form
a linear subspace with the ordinary vacuum norm. -/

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
open Disk.Cone (Realizes Member)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {P : Fiber} {F : Frame P l} {v w : ι → State}

theorem Magnetic.joint {m n : ℕ} {b : ∀ i, Bin (S i) (Fin m)}
    {c : ∀ i, Bin (S i) (Fin n)} (hb : Magnetic F b) (hc : Magnetic F c) :
    Magnetic F (fun i => (b i).joint (c i)) := by
  intro j x hx
  simp only [Bin.joint_gate]
  exact hb _ _ (hc _ _ hx)

theorem Represents.add (hv : Represents F S v) (hw : Represents F S w) :
    Represents F S (fun i => v i + w i) := by
  intro ε he
  obtain ⟨m,b,hb,hv⟩ := hv (ε/2) (half_pos he)
  obtain ⟨n,c,hc,hw⟩ := hw (ε/2) (half_pos he)
  refine ⟨m*n,_,hb.joint hc,?_⟩
  filter_upwards [hv,hw] with i hi hj
  obtain ⟨U,hu⟩ := hi
  obtain ⟨V,hv⟩ := hj
  refine ⟨Bin.together U V,?_⟩
  rw [Bin.blend_add]
  exact (dist_add_add_le ..).trans ((add_le_add hu hv).trans_eq (add_halves _))

theorem Represents.scale (hv : Represents F S v) (a : ℝ) :
    Represents F S (fun i => a • v i) := by
  intro ε he
  obtain ⟨m,b,hb,hv⟩ := hv (ε/(‖a‖+1)) (by positivity)
  refine ⟨m,b,hb,?_⟩
  filter_upwards [hv] with i hi
  obtain ⟨U,hu⟩ := hi
  refine ⟨Bin.times U a,?_⟩
  rw [Bin.blend_scale,← Cross.Plane.embed.dist_map,map_smul,map_smul,dist_eq_norm,
    ← smul_sub,norm_smul,← dist_eq_norm,Cross.Plane.embed.dist_map]
  have hh := (le_div_iff₀ (by positivity : 0 < ‖a‖+1)).mp hu
  linarith only [hh,dist_nonneg (x := v i) (y := (b i).blend U origin)]

def angular (F : Frame P l) (S : ∀ i, Mask (d i)) : Submodule ℝ P.E where
  carrier := {x | ∃ v, Realizes F v x ∧ Represents F S v}
  zero_mem' := ⟨fun _ => 0,by simp [Realizes]; exact tendsto_const_nhds,Represents.zero⟩
  add_mem' := by
    rintro x y ⟨v,hv,hv'⟩ ⟨w,hw,hw'⟩
    exact ⟨_,hv.add hw,hv'.add hw'⟩
  smul_mem' := by
    rintro a x ⟨v,hv,hv'⟩
    exact ⟨_,hv.scale a,hv'.scale a⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
