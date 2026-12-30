module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Future

/-! Every rotation of the plane is a finite product of Lorentz boosts of the
standard wedge and of the wedge with the two spatial axes exchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Rigid.Special.Axis (Dilation.rotate_apply)
open Rigid.Special.Axis.MagneticNet.Shear (Step action word word_cons word_append exists_word)
open Rigid.Special.Axis.MagneticNet.Swap (exchange exchange_apply exchange_twice)
open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge

/-- The same word with the two spatial axes exchanged. -/
def flip (w : List Step) : List Step := w.map fun s => (!s.1,s.2)

theorem word_flip (w : List Step) (p : Point) :
    word (flip w) p = exchange (word w (exchange p)) := by
  induction w with
  | nil => exact (exchange_twice p).symm
  | cons s w ih =>
    obtain ⟨b,r⟩ := s
    change action (!b,r) (word (flip w) p) = exchange (action (b,r) (word w (exchange p)))
    rw [ih]
    cases b
    · change exchange (boost r.val (exchange (exchange _))) = _
      rw [exchange_twice]
      rfl
    · exact (exchange_twice _).symm

private theorem product (a r q : ℝ) (p : Point) :
    let A := 1 + r + a*r
    let C := 1 - r + q*r
    let B := -r + q*(1+r) + a*C
    weylMove 0 a (exchange (weylMove 0 (2*r) (exchange (weylMove 0 q p)))) =
      (C^2*p.1 - 2*C*r*p.2.1 - r^2*p.2.2,
        -C*B*p.1 + (A*C+r*B)*p.2.1 + r*A*p.2.2,
        -B^2*p.1 + 2*A*B*p.2.1 + A^2*p.2.2) := by
  simp only [weylMove,nullMove,exchange_apply,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

/-- Rotations are words in the two boosts. -/
theorem exists_turn (θ : ℝ) : ∃ w : List Step, ∀ p, word w p = rotate θ p := by
  let r := Real.sin (θ/2)
  let c := Real.cos (θ/2)
  have hu : r^2+c^2 = 1 := Real.sin_sq_add_cos_sq _
  have hc : Real.cos θ = c^2-r^2 := by
    rw [show θ = 2*(θ/2) by ring,Real.cos_two_mul]
    linear_combination hu
  have hs : Real.sin θ = 2*r*c := by
    rw [show θ = 2*(θ/2) by ring,Real.sin_two_mul]
  by_cases hr : r = 0
  · refine ⟨[],fun p => ?_⟩
    have h1 : c^2 = 1 := by rw [← hu,hr]; ring
    rw [Rigid.Special.Axis.Dilation.rotate_apply,hc,hs,hr,h1]
    ext <;> simp [ofSpaceTime] <;> ring
  obtain ⟨u,hu'⟩ := exists_word ((c-1-r)/r)
  obtain ⟨v,hv⟩ := exists_word (2*r)
  obtain ⟨w,hw⟩ := exists_word ((c-1+r)/r)
  refine ⟨u ++ (flip v ++ w),fun p => ?_⟩
  rw [word_append,word_append,word_flip,hu',hv,hw,product]
  have hA : 1+r+(c-1-r)/r*r = c := by rw [div_mul_cancel₀ _ hr]; ring
  have hC : 1-r+(c-1+r)/r*r = c := by rw [div_mul_cancel₀ _ hr]; ring
  have hB : -r+(c-1+r)/r*(1+r)+(c-1-r)/r*c = -r := by
    field_simp
    linear_combination hu
  rw [hA,hC,hB,Rigid.Special.Axis.Dilation.rotate_apply,hc,hs]
  simp only [ofSpaceTime,Prod.mk.injEq]
  exact ⟨by linear_combination ((p.1-p.2.2)/2)*hu,by ring,by linear_combination ((p.2.2-p.1)/2)*hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
