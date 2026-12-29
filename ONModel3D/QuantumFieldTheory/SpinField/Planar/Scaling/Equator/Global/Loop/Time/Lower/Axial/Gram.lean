module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
import Mathlib.Tactic.Ring

/-! Represent the full signed displacement sequence by a single spatial translate of a heated vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Axial

open Set Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (Whole step forward)
open Light.Frequency (displacedSample)
open Recovery.Plane
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (Tested)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {m n : ℤ} {L M : ℕ} {x y : Whole ν} {P Q : Whole ν →L[ℂ] Whole ν}

private theorem shifted_power (M : ℕ) (j : ℤ) (hj : j.natAbs ≤ M) (x y : Whole ν) :
    inner ℂ (((Cone.U hν 0 ^ 2)^M) x) (((Cone.U hν 0 ^ 2)^((M:ℤ)-j).toNat) y) =
      inner ℂ x (Cone.spatial hν (Pi.single (1:Fin 3) (-2*j)) (by simp) y) := by
  rw [Cone.U_sq,Cone.spatial_pow,Cone.spatial_pow,
    Cone.spatial_inner,← mul_apply_eq_comp,Cone.spatial_add]
  have hcoord :
      -(M • (Pi.single (0:Fin 2).succ (2:ℤ) : Site)) +
        ((M:ℤ)-j).toNat • (Pi.single (0:Fin 2).succ (2:ℤ) : Site) =
      Pi.single (1:Fin 3) (-2*j) := by
    funext l
    have he : (0:Fin 2).succ = (1:Fin 3) := rfl
    by_cases hl : l = 1
    · subst l
      simp only [he,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.single_eq_same]
      simp only [nsmul_eq_mul]
      omega
    simp [he,Pi.single_eq_of_ne hl]
  simp only [hcoord]

theorem gram (hmn : m ≤ n) (M : ℕ) (hL : 0 < L)
    (hx : Word.Prepared hν false (0:Fin 2).succ m x)
    (hy : Word.Prepared hν false (0:Fin 2).succ m y)
    (p : Tested hν true (0:Fin 2).succ n P) (q : Tested hν false (0:Fin 2).succ m Q) :
    ∃ v w : Whole ν, ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ ∀ j : ℤ, j ≠ 0 → j.natAbs < L → j.natAbs ≤ M →
      displacedSample (step hν) P Q x y L j =
        inner ℂ v (((Cone.U hν 0 ^ 2)^((M:ℤ)-j).toNat) ((forward hν ^ (n-m).toNat) w)) := by
  obtain ⟨F,G,hFb,hGb,hF,hG,hFr,hGr,he⟩ := Crossing.axial_integral hν hL hx hy p q
  obtain ⟨F',G',hFb',hGb',hF',hG',hFr',hGr',hs⟩ :=
    Horizontal.swap hν m n hF hG hFb hGb hFr hGr
  obtain ⟨v,w,hv,hw,ht⟩ := Horizontal.transfer hν hmn hF' hG' hFb' hGb' hFr' hGr'
  refine ⟨((Cone.U hν 0 ^ 2)^M) v,w,?_,hw,fun j hj h1 h2 => ?_⟩
  · rwa [Cone.U_sq,Cone.spatial_pow,Cone.spatial_norm]
  rw [he j hj h1,hs j,ht j,shifted_power hν M j h2]

end Axial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
