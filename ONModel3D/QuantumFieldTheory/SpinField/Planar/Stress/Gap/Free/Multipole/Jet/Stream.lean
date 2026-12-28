module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Orbit

/-! # Smooth charge descendants along a radial insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {F : Section W H} {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}

open Tier.Ward.Velocity

theorem Balanced.word (hb : Balanced A δ F) (ha : A.Law)
    {X} (hw : Ray.Word (onRange F A δ) X) :
    ∃ (Y : Module.End ℝ (Test W H)) (Z : Module.End ℝ (Section W H)),
      (∀ J, X (lift F J) = lift F (Y J)) ∧
        (∀ J G, (Y J).val G = J.val (Z G)) := by
  induction hw with
  | one => exact ⟨1,1,fun _ => rfl,fun _ _ => rfl⟩
  | dil => exact ⟨_,advance A δ D,hb.lift_D ha,fun _ _ => rfl⟩
  | raise i => exact ⟨_,advance A δ (P i),hb.lift_P i,fun _ _ => rfl⟩
  | lower i => exact ⟨_,advance A δ (K i),hb.lift_K i,fun _ _ => rfl⟩
  | axis i =>
    exact ⟨_,advance A δ (M (i+1) (i+2)),hb.lift_T ha i,fun _ _ => rfl⟩
  | neg _ ih =>
    obtain ⟨Y,Z,hy,hz⟩ := ih
    refine ⟨-Y,(-1 : ℝ) • Z,fun _ => by rw [LinearMap.neg_apply,hy,LinearMap.neg_apply,map_neg],?_⟩
    intro J G
    change -((Y J).val G) = J.val ((-1:ℝ) • (Z G))
    rw [hz,map_smul,neg_one_smul]
  | mul _ _ ih ik =>
    obtain ⟨Y,Z,hy,hz⟩ := ih
    obtain ⟨U,V,hu,hv⟩ := ik
    exact ⟨Y*U,V*Z,fun _ => by simp only [mul_apply_eq_comp,hu,hy],
      fun _ _ => by simp only [mul_apply_eq_comp,hz,hv]⟩

def inc (F : Section W H) : Range F →ₗᵢ[ℝ] H := (eval F).range.subtypeₗᵢ

def stream (F : Section W H) (j : ℕ) (x : W) (z : Point 2) (r : ℝ) : Range F :=
  r^j • atom F (r • z) x

theorem inc_stream (F : Section W H) (j : ℕ) (x : W) (z : Point 2) (r : ℝ) :
    inc F (stream F j x z r) = r^j • F.val x (r • z) := rfl

theorem good_smul (hz : radius z = 1) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Good (r • z) := by
  have he : radius (r • z) = r := by rw [Geometry.radius_smul hr.1.le,hz,mul_one]
  refine ⟨fun h => hr.1.ne' ?_,he.trans_lt hr.2⟩
  rw [← he,h]
  simp [radius]

theorem tangent (z : Point 2) (r : ℝ) :
    HasDerivAt (fun t : ℝ => t • z) z r := by
  simpa using! (hasDerivAt_id' r).smul_const z

theorem Balanced.smooth_word (hb : Balanced A δ F) (ha : A.Law) (j : ℕ)
    (x : W) (hz : radius z = 1) {X} (hw : Ray.Word (onRange F A δ) X)
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (fun t => inc F (X (stream F j x z t))) r := by
  obtain ⟨Y,Z,hy,h⟩ := hb.word ha hw
  have hd := (diff (Z F) x (good_smul hz hr)).comp r (tangent z r).differentiableAt
  refine (((hasDerivAt_id' r).differentiableAt.pow j).smul hd).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
  dsimp only [Function.comp_apply,stream]
  rw [map_smul,map_smul,atom_lift F x (good_smul hz ht),hy]
  exact congrArg ((t^j) • ·) (h (point x (good_smul hz ht)) F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
