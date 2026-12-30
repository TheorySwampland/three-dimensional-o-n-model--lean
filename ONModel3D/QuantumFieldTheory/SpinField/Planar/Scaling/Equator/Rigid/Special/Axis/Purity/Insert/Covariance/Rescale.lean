module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescaling a cubic germ by a unitary preserves its reality and locality
if the unitary rescales heat and the open regions on the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial
open scoped Topology InnerProductSpace ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {g f : Germ R heat (Fin 3)}

variable {V : Motion H} {q : ℝ}

/-- Positive heat of length a is carried to heat of length q a. -/
def HeatScale (heat : ℝ → H →L[ℂ] H) (V : Motion H) (q : ℝ) : Prop :=
  ∀ a, 0 ≤ a → V.conjStarAlgEquiv (heat a) = heat (q*a)

/-- The action of a change of scale on open plane regions. -/
def Maps (net : Set ℂ → VonNeumannAlgebra H) (V : Motion H) (q : ℝ) : Prop :=
  ∀ D, IsOpen D → ∀ X ∈ net D, V.conjStarAlgEquiv X ∈ net ((fun z : ℂ => q • z) '' D)

/-- Uniform growth of order three for all positive heat lengths. -/
def Cubic (g : Germ R heat (Fin 3)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k a, 0 < a → ‖g.op k a a‖ ≤ C*a^(-(3:ℝ))

/-- Pull a cubic germ back by a spatial scaling of factor q. -/
def rescaled (hb : Cubic g) (hq : 0 < q) (hv : HeatScale heat V q) : Germ R heat (Fin 3) where
  op k a b := ((q^3 : ℝ) : ℂ) • V.conjStarAlgEquiv.symm (g.op k (q*a) (q*b))
  left k {a b c} ha hb' hc := by
    apply (show Function.Injective V.conjStarAlgEquiv from V.conjStarAlgEquiv.injective)
    rw [map_mul,hv c hc,map_smul,map_smul,StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.apply_symm_apply,mul_smul_comm,
      g.left k (mul_pos hq ha) (mul_pos hq hb') (mul_nonneg hq.le hc),mul_add]
  right k {a b c} ha hb' hc := by
    apply (show Function.Injective V.conjStarAlgEquiv from V.conjStarAlgEquiv.injective)
    rw [map_mul,hv c hc,map_smul,map_smul,StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.apply_symm_apply,smul_mul_assoc,
      g.right k (mul_pos hq ha) (mul_pos hq hb') (mul_nonneg hq.le hc),mul_add]
  order := 3
  bound k := by
    obtain ⟨C,hC,h⟩ := hb
    refine ⟨q^3*C*q^(-(3:ℝ)),by positivity,fun a ha => ?_⟩
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),StarAlgEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left (h k _ (mul_pos hq ha.1)) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hq.le ha.1.le]
    push_cast
    ring

variable (hb : Cubic g) (hq : 0 < q) (hv : HeatScale heat V q)

theorem rescaled_op (k : Fin 3) (a b : ℝ) :
    V.conjStarAlgEquiv ((rescaled hb hq hv).op k a b) = ((q^3:ℝ):ℂ) • g.op k (q*a) (q*b) := by
  change V.conjStarAlgEquiv (((q^3:ℝ):ℂ) • V.conjStarAlgEquiv.symm (g.op k (q*a) (q*b))) = _
  rw [map_smul,StarAlgEquiv.apply_symm_apply]

theorem rescaled_apply (k : Fin 3) (a b : ℝ) (v : H) :
    V ((rescaled hb hq hv).op k a b v) = q^3 • g.op k (q*a) (q*b) (V v) := by
  have h := DFunLike.congr_fun (rescaled_op hb hq hv k a b) (V v)
  rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    _root_.smul_apply,Complex.coe_smul] at h

theorem rescaled_real (hr : g.Real) : (rescaled hb hq hv).Real := by
  intro k a b ha hb' u v
  rw [← V.inner_map_map u,← V.inner_map_map _ v,rescaled_apply,rescaled_apply,
    inner_smul_left_eq_smul,inner_smul_right_eq_smul,hr k _ _ (mul_pos hq ha) (mul_pos hq hb')]

theorem rescaled_local (hm : Maps net V q) (hg : g.Local net) :
    (rescaled hb hq hv).Local net := by
  intro k L hL
  obtain ⟨C,hC,h⟩ := hg k _ (mul_pos hq hL)
  refine ⟨q^3*C*q,by positivity,fun D ho hd X hX a ha b hb' s hs => ?_⟩
  let E := (fun z : ℂ => q • z) '' D
  have he : ∀ z ∈ E, q*L ≤ ‖z‖ := by
    rintro _ ⟨z,hz,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact mul_le_mul_of_nonneg_left (hd z hz) hq.le
  have h₁ := h E (isOpenMap_smul₀ hq.ne' D ho) he _ (hm D ho X hX)
    _ (mul_le_mul_of_nonneg_left ha hq.le) _ (mul_le_mul_of_nonneg_left hb' hq.le)
    _ ⟨mul_pos hq hs.1,mul_le_mul_of_nonneg_left hs.2 hq.le⟩
  rw [← StarAlgEquiv.norm_map V.conjStarAlgEquiv,map_sub,map_mul,map_mul,map_mul,map_mul,
    rescaled_op,rescaled_op,hv a (hL.trans_le ha).le,hv b (hL.trans_le hb').le,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_add q a s,mul_add q s b]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  rw [StarAlgEquiv.norm_map]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance
end
