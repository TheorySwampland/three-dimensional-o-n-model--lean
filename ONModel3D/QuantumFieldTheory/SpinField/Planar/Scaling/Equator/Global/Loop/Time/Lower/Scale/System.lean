module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Space
public import UniqueCFT.Geometry.Wedge.Strong
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The scaled net inherits the modular paths, Weyl action and strong continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Filter
open UniqueCFT.Geometry.Wedge
open scoped Pointwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A change of length leaves the null rotations unchanged and scales
both translations, including the central term of the product. -/
def weyl (W : Weyl (Motion H)) (s : ℝ) : Weyl (Motion H) where
  vertical := W.vertical.scale (exp s)
  op a b := W.op (exp s*a) b
  product a b d e := by
    rw [W.product,mul_add,show b*(exp s*d)-exp s*a*e = exp s*(b*d-a*e) by ring]
    rfl
  central a b t := W.central _ _ _

theorem null_smul (s a b c : ℝ) (p : Point) :
    nullMove (exp s*a) b (exp s*c) (exp s • p) = exp s • nullMove a b c p := by
  simp only [nullMove,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring⟩

theorem boost_smul (s r : ℝ) (p : Point) :
    boost r (exp s • p) = exp s • boost r p := by
  simp only [boost,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring⟩

def system (S : UniqueCFT.Geometry.Wedge.System H) (s : ℝ) :
    UniqueCFT.Geometry.Wedge.System H where
  net := units S.net s
  modular := S.modular
  weyl := weyl S.weyl s
  flow f := S.flow (dilation (exp s) f)
  path {f} hf := by
    rw [base, profile]
    exact S.path (allowed (exp_pos _) hf)
  vacuum_weyl a b := S.vacuum_weyl _ _
  vacuum_vertical c := S.vacuum_vertical _

  weyl_image a b U ho := by
    rw [alg, alg]
    change conjugate (S.weyl.op (exp s * a) b) _ = _
    rw [S.weyl_image _ _ _ (ho.smul₀ (exp_pos s).ne')]
    apply congrArg S.net.alg
    apply map_image
    intro p
    rw [weylMove,weylMove,mul_assoc]
    exact null_smul _ _ _ _ _
  vertical_image c U ho := by
    rw [alg, alg]
    change conjugate (S.weyl.vertical (exp s * c)) _ = _
    rw [S.vertical_image _ _ (ho.smul₀ (exp_pos s).ne')]
    apply congrArg S.net.alg
    apply map_image
    intro p
    simpa only [mul_zero] using null_smul s 0 0 c p
  boost_image r hr U ho := by
    rw [base,alg,alg,S.boost_image _ hr _ (ho.smul₀ (exp_pos s).ne')]
    exact congrArg S.net.alg (map_image s U (boost_smul s r))
  boost_weyl r hr a b := by
    rw [base]
    exact S.boost_weyl r hr (exp s*a) b
  boost_vertical r hr c := by
    rw [base]
    have h := S.boost_vertical r hr (exp s*c)
    rw [mul_left_comm r (exp s)] at h
    exact h

variable {S : UniqueCFT.Geometry.Wedge.System H}

theorem cone (S : UniqueCFT.Geometry.Wedge.System H) (s : ℝ) :
    (system S s).cone = S.cone.scale (exp s)⁻¹ := by
  change S.flow (dilation (exp s) (quad 1)) = _
  have he : dilation (exp s) (quad 1) = quad (exp s)⁻¹ := by
    funext y
    rw [dilation,quad_apply,quad_apply]
    field_simp
  rw [he,S.cone_scale (inv_pos.mpr (exp_pos s))]

theorem strong (h : S.Strong) (s : ℝ) : (system S s).Strong := by
  have he (r : ℝ) : Tendsto (fun x : ℝ => r*x) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul r)
  refine ⟨fun ξ => (h.vertical ξ).comp (he (exp s)), ?_⟩
  rw [cone]
  exact fun ξ => (h.cone ξ).comp (he (exp s)⁻¹)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
