module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Modular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The quotient of boosts at two edges is a translation. Two boost parameters
suffice to obtain every time translation using only the plane nets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Rigid.Special.Axis.MagneticNet.Null (Spectrum translate)
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Planar (represent)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K} {U : H ≃ₗᵢ[ℂ] K}
    (ht : T.Covariant G.net.alg) (ht' : T'.Covariant G'.net.alg)
    (hv : ∀ p, T.op p G.vacuum = G.vacuum) (hv' : ∀ p, T'.op p G'.vacuum = G'.vacuum)
    (hs : Spectrum T) (hs' : Spectrum T')
    (hu : U G.vacuum = G'.vacuum)
    (he : ∀ X : Set ℂ, IsOpen X → represent U (planeNet G.net X) = planeNet G'.net X)

include ht ht' hv hv' hs hs' hu he

private noncomputable def displacement (s r : ℝ) : Point := (s,0,s) + boost r (-(s,0,s))

private theorem intertwine_displacement (s r : ℝ) (hr : 0 < r) (x : H) :
    U (T.op (displacement s r) x) = T'.op (displacement s r) (U x) := by
  let p : Point := (s,0,s)
  let B := boostAt G.vacuum (G.net.cut 0) r
  let B' := boostAt G'.vacuum (G'.net.cut 0) r
  obtain ⟨y, rfl⟩ := B.surjective x
  have h₀ : U (B y) = B' (U y) := by
    have h := axis_boost ht ht' hv hv' hu he 0 r y
    change T'.op (-(0 : Point)) (U (T.op 0 (B y))) = B' (T'.op (-(0 : Point)) (U (T.op 0 y))) at h
    rw [neg_zero, T'.zero, T.zero] at h
    exact h
  have h₁ : U (T.op p (B (T.op (-p) y))) = T'.op p (B' (T'.op (-p) (U y))) := by
    have h := axis_boost ht ht' hv hv' hu he s r (T.op (-p) y)
    change T'.op (-p) (U (T.op p (B (T.op (-p) y)))) =
      B' (T'.op (-p) (U (T.op p (T.op (-p) y)))) at h
    rw [show T.op p (T.op (-p) y) = y from (translation T p).apply_symm_apply y] at h
    exact (translation T' p).symm_apply_eq.mp h
  have h₂ : B (T.op (-p) y) = T.op (boost r (-p)) (B y) := (translate ht hv hs).1 r hr _ _
  have h₃ : B' (T'.op (-p) (U y)) = T'.op (boost r (-p)) (B' (U y)) :=
    (translate ht' hv' hs').1 r hr _ _
  rw [h₂, h₃] at h₁
  rw [h₀, displacement, T.add, T'.add]
  exact h₁

theorem intertwine_time (t : ℝ) (x : H) :
    U (T.op (ofSpaceTime t 0 0) x) = T'.op (ofSpaceTime t 0 0) (U x) := by
  have hd : ofSpaceTime t 0 0 = displacement (-2*t/3) 2 + displacement (2*t/3) (1/2) := by
    ext <;> simp [ofSpaceTime, displacement, boost] <;> ring
  rw [hd, T.add, T'.add]
  change U (T.op (displacement (-2*t/3) 2) (T.op (displacement (2*t/3) (1/2)) x)) =
    T'.op (displacement (-2*t/3) 2) (T'.op (displacement (2*t/3) (1/2)) (U x))
  rw [intertwine_displacement ht ht' hv hv' hs hs' hu he _ 2 (by norm_num),
    intertwine_displacement ht ht' hv hv' hs hs' hu he _ (1/2) (by norm_num)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
