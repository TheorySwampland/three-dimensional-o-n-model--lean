module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
public import UniqueCFT.Geometry.Pulse.Plane

/-! A vacuum symmetry of the base wedge that commutes with spatial
translations commutes with all translations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {U : Motion H}

/-- Preserving the vacuum and the base wedge algebra entails commutation
with the corresponding modular motions. -/
theorem commute_boost (hu : U G.vacuum = G.vacuum)
    (hm : conjugate U (G.net.cut 0) = G.net.cut 0) (r : ℝ) (x : H) :
    U (boostAt G.vacuum (G.net.cut 0) r x) = boostAt G.vacuum (G.net.cut 0) r (U x) := by
  let B := boostAt G.vacuum (G.net.cut 0) r
  have he : B = U * B * U⁻¹ := by
    dsimp only [B]
    rw [boostAt_eq G.base]
    exact unitary_covariant G.base.1 G.base.2 hm hu G.base.1 G.base.2 _
  have hx := DFunLike.congr_fun he (U x)
  change B (U x) = U (B (U.symm (U x))) at hx
  rw [U.symm_apply_apply] at hx
  exact hx.symm

/-- The spatial plane and its image under one nontrivial boost
generate all spacetime translations. -/
theorem commute_translation (ht : T.Covariant G.net.alg)
    (hv : ∀ p, T.op p G.vacuum = G.vacuum) (h : Spectrum T)
    (hu : U G.vacuum = G.vacuum) (hm : conjugate U (G.net.cut 0) = G.net.cut 0)
    (hspace : ∀ y : ℂ, ∀ x, U (T.op (plane y) x) = T.op (plane y) (U x)) :
    ∀ p x, U (T.op p x) = T.op p (U x) := by
  let B := boostAt G.vacuum (G.net.cut 0) 2
  have hmB (x : H) : U (B x) = B (U x) := commute_boost hu hm 2 x
  have hBT (p : Point) (x : H) : B (T.op p x) = T.op (boost 2 p) (B x) :=
    (translate ht hv h).1 2 (by norm_num) p x
  have hboost (y : ℂ) (x : H) :
      U (T.op (boost 2 (plane y)) x) = T.op (boost 2 (plane y)) (U x) := by
    obtain ⟨z, rfl⟩ := B.surjective x
    calc
      _ = U (B (T.op (plane y) z)) := congrArg U (hBT (plane y) z).symm
      _ = B (U (T.op (plane y) z)) := hmB _
      _ = B (T.op (plane y) (U z)) := congrArg B (hspace y z)
      _ = T.op (boost 2 (plane y)) (B (U z)) := hBT (plane y) (U z)
      _ = _ := congrArg (T.op (boost 2 (plane y))) (hmB z).symm
  rintro ⟨a,b,c⟩ x
  let y : ℂ := ⟨b,(4*a-c)/3⟩
  let z : ℂ := ⟨0,2*(c-a)/3⟩
  have hp : (a,b,c) = plane y + boost 2 (plane z) := by
    apply Prod.ext
    · change a = (4*a-c)/3 + (2*(c-a)/3)/2
      ring
    · apply Prod.ext
      · change b = b + 0
        rw [add_zero]
      · change c = (4*a-c)/3 + 2*(2*(c-a)/3)
        ring
  rw [hp, T.add]
  simp only [mul_apply_eq_comp]
  rw [hspace, hboost]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
