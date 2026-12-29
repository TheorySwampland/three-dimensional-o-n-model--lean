module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Steep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Sample

/-! The same operator on a compact Lipschitz graph is supported at every translated height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {A B : H →L[ℂ] H} {C D : Set Point}

open UniqueCFT.Entropy.Pulse (RailMotion)

variable (K : Kinematics G) {T : Translation H}

theorem at_vacuum (B : H →L[ℂ] H) (t : ℝ) :
    (K.weyl.vertical t).conjStarAlgEquiv B G.vacuum = K.weyl.vertical t (B G.vacuum) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show (K.weyl.vertical t).symm G.vacuum = G.vacuum from
      (K.weyl.vertical t).symm_apply_eq.mpr (K.vacuum_vertical t).symm]

theorem Supported.real (hT : T.Covariant G.net.alg)
    (hA : Supported G C A) (ha : star A = A) (hC : IsCompact C) (hs : Steep C)
    (a b t : ℝ) (ht : 2*|t| < |a-b|) :
    (inner ℂ (T.act (side a) A G.vacuum) (K.weyl.vertical t
      (T.act (side b) A G.vacuum))).im = 0 := by
  rw [← at_vacuum]
  apply real_inner (star_act T _ ha) (star_move _ (star_act T _ ha))
  have h (x : ℝ) : IsCompact ((· + side x) '' C) :=
    hC.image (continuous_id.add continuous_const)
  exact (hA.act hT _).commute
    ((hA.act hT _).move (continuous_null t) (K.vertical_image t))
    (h a) ((h b).image (continuous_null t)) (hs.space a b t ht)

theorem Supported.stationary (hT : T.Covariant G.net.alg)
    (hA : Supported G C A) (ha : star A = A) (hC : IsCompact C) (hs : Steep C)
    (t : ℝ) : (K.weyl.vertical t).conjStarAlgEquiv A = A := by
  refine ((hA.move (continuous_null t) (K.vertical_image t)).ext hA
    (hC.image (continuous_null t)) hC ?_)
  rw [at_vacuum]
  have hx : Continuous (fun a : ℝ => T.act (side a) A G.vacuum) :=
    (continuous_act T A G.vacuum).comp continuous_side
  have hh := sample (V := K.weyl.vertical) K.verticalAxis_real hx
    (hA.real K hT ha hC hs) t
  have hz : T.act (side 0) A = A := by
    rw [show side 0 = 0 from rfl]
    simp [Translation.act,T.zero]
  rwa [hz] at hh

include K in
theorem Supported.null (hT : T.Covariant G.net.alg)
    (hA : Supported G C A) (ha : star A = A) (hC : IsCompact C) (hs : Steep C)
    (t : ℝ) : Supported G (nullMove 0 0 t '' C) A := by
  have hv := hA.move (continuous_null t) (K.vertical_image t)
  rwa [hA.stationary K hT ha hC hs t] at hv

include K in
theorem Supported.height (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hA : Supported G C A) (ha : star A = A) (hC : IsCompact C) (hs : Steep C)
    (t : ℝ) : Supported G ((· + (t,0,t)) '' C) A := by
  have hv := hA.null K hT ha hC hs t
  have hR := hv.move (continuous_railFrame 0) R.image
  have hh := hR.null K hT (star_move _ ha)
    ((hC.image (continuous_null t)).image (continuous_railFrame 0)) (hs.null t).reflect (-t)
  intro U hu h
  have hi : nullMove 0 0 (-t) '' (railFrame 0 '' (nullMove 0 0 t '' C)) ⊆ railFrame 0 '' U := by
    rintro _ ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
    refine ⟨p+(t,0,t),h (mem_image_of_mem _ hp),?_⟩
    simp [railFrame,vertical_formula,neg_add_rev,add_comm]
  have hm := hh _ (isOpen_railFrame 0 hu) hi
  rwa [← R.image _ hu,mem_conjugate,StarAlgEquiv.symm_apply_apply] at hm

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
