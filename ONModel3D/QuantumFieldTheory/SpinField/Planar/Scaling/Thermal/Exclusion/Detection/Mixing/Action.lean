module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pull

/-! A quarter turn on the physical subspace inherits its metric
and order properties from the actual Gibbs rotation. In a simple ground
space preserving the charge suffices to fix the normalized vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber level)
open Positive.Cross (Space Frame inner_move)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
    {C : Frame P l} {U : P.E →L[ℝ] P.E} {x : P.E}

def Action (C : Frame P l) (U : P.E →L[ℝ] P.E) : Prop :=
  ∀ x, Tendsto (fun i => dist (spin (C.lift i x)) (C.lift i (U x))) l (𝓝 0)

theorem Action.isometric [l.NeBot] (h : Action C U) (x : P.E) : ‖U x‖ = ‖x‖ := by
  refine tendsto_nhds_unique (C.norm _) ((C.norm x).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (h x)
  rw [← spin.norm_map (C.lift i x),Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

theorem Action.positive [l.NeBot] (h : Action C U) (hp : PositivePlane C)
    (ho : Order P χ) (hx : x ∈ P.positive) : U x ∈ P.positive := by
  obtain ⟨X,hX,hx'⟩ := hp _ hx
  have hm : Tendsto (fun i => dist (spin (X i)) (C.lift i (U x))) l (𝓝 0) := by
    have ht := hx'.add (h x)
    rw [zero_add] at ht
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
    simpa only [spin.isometry.dist_eq] using
      dist_triangle (spin (X i)) (spin (C.lift i x)) (C.lift i (U x))
  have hn : Tendsto (fun i => ‖spin (X i)‖) l (𝓝 (‖U x‖)) := by
    refine (C.norm _).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hm)
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  apply (ho.dual _).mpr
  intro z hz
  obtain ⟨Z,hZ,hz'⟩ := hp _ hz
  have h₁ := inner_move (C.product (U x) z) hm (C.norm z)
  have h₂ : Tendsto (fun i => ⟪C.lift i z,spin (X i)⟫_ℝ) l (𝓝 ⟪U x,z⟫_ℝ) :=
    h₁.congr fun _ => real_inner_comm ..
  refine ge_of_tendsto (inner_move h₂ hz' hn) ?_
  filter_upwards [hX,hZ] with i hi hj
  refine plane_inner_nonneg hj ?_
  filter_upwards [turn_preserving.quasiMeasurePreserving.ae hi,
    Lp.coeFn_compMeasurePreserving (X i) turn_preserving] with σ hσ he
  exact hσ.trans_eq he.symm

theorem Action.ground [l.NeBot] (h : Action C U) (hp : PositivePlane C)
    (ho : Order P χ) (hs : SimpleBottom P χ)
    (he : ∀ x, U (P.heat x) = P.heat (U x))
    (hc : ∀ x, U (P.project χ x) = P.project χ (U x)) :
    U (P.ground χ) = P.ground χ := by
  have h₁ : U (P.ground χ) ∈ level P.heat (P.bottom χ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change P.heat _ = _
    rw [← he,show P.heat (P.ground χ) = _ from Module.End.mem_eigenspace_iff.mp
      (P.eigen χ),map_smul]
  have h₂ : P.project χ (U (P.ground χ)) = U (P.ground χ) := by rw [← hc,P.own]
  obtain ⟨c,hc'⟩ := hs _ h₁ h₂
  have hn := h.isometric (P.ground χ)
  rw [hc',norm_smul,Real.norm_eq_abs,P.unit,mul_one] at hn
  have hi := (ho.dual _).mp (h.positive hp ho (P.pos χ)) _ (P.pos χ)
  rw [hc',real_inner_smul_left,real_inner_self_eq_norm_sq,P.unit,one_pow,mul_one] at hi
  rw [abs_of_nonneg hi] at hn
  rw [hc',hn,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
