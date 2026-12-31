module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Squared Euclidean distance of the two normals is preserved by
both elementary moves and controls their vertical separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path

open Metric Set Real
open Refined.Latitude (belt widths)
open scoped ComplexConjugate


def gap (p q : Aim) : ℝ := (p.v-q.v)^2 + ‖p.w-q.w‖^2

theorem equal {p q : Aim} (hv : p.v = q.v) (hw : p.w = q.w) : p = q := by
  cases p
  cases q
  simp_all

theorem spin_gap (u : Circle) (p q : Aim) :
    gap (spin u p) (spin u q) = gap p q := by
  simp only [gap,spin,← mul_sub,norm_mul,Circle.norm_coe,one_mul]

theorem tilt_gap (α : ℝ) (p q : Aim) :
    gap (tilt α p) (tilt α q) = gap p q := by
  simp only [gap,tilt,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [congrArg (fun t => t * ((p.v-q.v)^2+(p.w.re-q.w.re)^2))
    (sin_sq_add_cos_sq α)]

theorem safe {p q : Aim} (h : -(1/50) ≤ p.v) (hd : gap p q ≤ (1/50)^2) : q.Safe := by
  unfold Aim.Safe
  unfold gap at hd
  have hl : (p.v-q.v)^2 ≤ (1/50:ℝ)^2 := by linarith only [hd,sq_nonneg ‖p.w-q.w‖]
  have hm := le_of_sq_le_sq hl (by norm_num)
  linarith

theorem unit_move {w z : ℂ} (h : ‖w‖ = ‖z‖) :
    ∃ u : Circle, (u:ℂ)*w = z := by
  by_cases he : w = 0
  · have hz : z = 0 := norm_eq_zero.mp (by rw [← h,he,norm_zero])
    exact ⟨1,by simp [he,hz]⟩
  have hu : ‖z/w‖ = 1 := by rw [norm_div,← h,div_self (norm_ne_zero_iff.mpr he)]
  exact ⟨⟨z/w,mem_sphere_zero_iff_norm.mpr hu⟩,div_mul_cancel₀ _ he⟩

theorem longitude {p q : Aim} (h : p.v = q.v) : ∃ u, spin u p = q := by
  have hw : ‖p.w‖ = ‖q.w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hu := p.unit
    rw [h] at hu
    exact (add_left_cancel (hu.trans q.unit.symm))
  obtain ⟨u,he⟩ := unit_move hw
  exact ⟨u,equal h he⟩

def pole : Aim := Aim.mark 0 0

theorem fix_pole (u : Circle) : spin u pole = pole := by
  refine equal (p := spin u pole) (q := pole) rfl ?_
  have h : pole.w = 0 := by simp [pole,Aim.mark,Complex.ext_iff]
  change (u:ℂ) * pole.w = pole.w
  rw [h,mul_zero]

theorem pole_gap (p : Aim) : gap pole p = 2-2*p.v := by
  have h : pole.w = 0 := by simp [pole,Aim.mark,Complex.ext_iff]
  rw [gap,h,zero_sub,norm_neg,show pole.v = 1 by simp [pole,Aim.mark]]
  linarith only [p.unit]

theorem along_pole {p q : Aim} (hp : p.Safe) (hq : q.Safe) (h : gap pole p = gap pole q) :
    Chain pole p pole q := by
  rw [pole_gap,pole_gap] at h
  have hn : pole.Safe := by norm_num [pole,Aim.Safe,Aim.mark]
  obtain ⟨u,hu⟩ := longitude (p := p) (q := q) (by linarith)
  have hm := Chain.move (Step.turn u) hn hp (by rw [fix_pole]; exact hn) (by rw [hu]; exact hq)
  rwa [hu,fix_pole] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path
end
