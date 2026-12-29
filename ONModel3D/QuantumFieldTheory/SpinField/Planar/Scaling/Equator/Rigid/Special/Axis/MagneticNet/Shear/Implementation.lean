module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Geometry.Wedge.Translation

/-! Geometric implementation on the physical vacuum net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open Set
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Implements (G : Ground H) (T : Translation H) (f : Point → Point) (V : Motion H) : Prop where
  vacuum : V G.vacuum = G.vacuum
  translate : ∀ p x, V (T.op p x) = T.op (f p) (V x)
  image : ∀ O, IsOpen O → conjugate V (G.net.alg O) = G.net.alg (f '' O)
  open_map : IsOpenMap f

namespace Implements

variable {G : Ground H} {T : Translation H} {f g : Point → Point} {V W : Motion H}

theorem one (G : Ground H) (T : Translation H) : Implements G T id 1 where
  vacuum := rfl
  translate _ _ := rfl
  image O _ := by rw [conjugate_one, image_id]
  open_map O hO := by rwa [image_id]

theorem mul (hV : Implements G T f V) (hW : Implements G T g W) :
    Implements G T (f ∘ g) (V * W) where
  vacuum := by
    change V (W G.vacuum) = G.vacuum
    rw [hW.vacuum, hV.vacuum]
  translate p x := by
    change V (W (T.op p x)) = T.op (f (g p)) (V (W x))
    rw [hW.translate, hV.translate]
  image O ho := by
    rw [conjugate_mul, hW.image O ho, hV.image _ (hW.open_map O ho), image_comp]
  open_map O ho := by
    rw [image_comp]
    exact hV.open_map _ (hW.open_map O ho)

theorem inv (hV : Implements G T f V) (hg : IsOpenMap g)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f) : Implements G T g V⁻¹ where
  vacuum := by
    change V.symm G.vacuum = G.vacuum
    apply V.injective
    rw [V.apply_symm_apply, hV.vacuum]
  translate p x := by
    change V.symm (T.op p x) = T.op (g p) (V.symm x)
    apply V.injective
    rw [V.apply_symm_apply, hV.translate, V.apply_symm_apply, hgf p]
  image O ho := by
    let e : Point ≃ Point := ⟨f,g,hfg,hgf⟩
    have he : f '' (g '' O) = O := e.image_symm_image O
    calc
      conjugate V⁻¹ (G.net.alg O) = conjugate V⁻¹ (conjugate V (G.net.alg (g '' O))) := by
        rw [hV.image _ (hg _ ho), he]
      _ = _ := conjugate_inv V _
  open_map := hg

theorem same (hV : Implements G T f V) (hW : Implements G T f W) :
    Implements G T id (W⁻¹ * V) where
  vacuum := by
    change W.symm (V G.vacuum) = G.vacuum
    rw [hV.vacuum]
    apply W.injective
    rw [W.apply_symm_apply, hW.vacuum]
  translate p x := by
    change W.symm (V (T.op p x)) = T.op p (W.symm (V x))
    apply W.injective
    rw [W.apply_symm_apply, hV.translate, hW.translate, W.apply_symm_apply]
  image O ho := by
    rw [conjugate_mul, hV.image O ho, ← hW.image O ho, conjugate_inv, image_id]
  open_map O hO := by rwa [image_id]

theorem trivial (hV : Implements G T id V) (r : ℝ) :
    Commute V (boostAt G.vacuum (G.net.cut 0) r) := by
  let B := boostAt G.vacuum (G.net.cut 0) r
  have hM : conjugate V (G.net.cut 0) = G.net.cut 0 := by
    simpa only [Net.cut, image_id] using hV.image (region 0) (isOpen_region 0)
  have he : B = V * B * V⁻¹ := by
    dsimp only [B]
    rw [boostAt_eq G.base]
    exact unitary_covariant G.base.1 G.base.2 hM hV.vacuum G.base.1 G.base.2 _
  show V * B = B * V
  calc
    V * B = (V * B * V⁻¹) * V := by rw [mul_assoc (V * B), inv_mul_cancel, mul_one]
    _ = B * V := by rw [← he]

end Implements
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
