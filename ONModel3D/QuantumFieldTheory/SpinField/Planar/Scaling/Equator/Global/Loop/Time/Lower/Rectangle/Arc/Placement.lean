module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Geometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The translated small disk fits strictly inside the original disk.
The retained set stays away from the circular seam under the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric Real

variable {L r d : ℝ}

theorem circle_shift_room (hL : 0 < L) (hd : 0 < d) (hdr : d < r) (hsmall : r < L/8) :
    let c : ℂ := (↑(√(L^2-r^2)) : ℂ) - ↑(√(L^2-d^2))
    closedBall (0 : ℂ) d ⊆ (fun z => z+c) ⁻¹' ball 0 r := by
  intro c z hz
  have hc : ‖c‖ ≤ (r-d)/4 := circle_center_shift hL hd hdr hsmall
  have hn : ‖z‖ ≤ d := by simpa only [mem_closedBall,dist_zero_right] using hz
  change z+c ∈ ball 0 r
  rw [mem_ball,dist_zero_right]
  exact (norm_add_le z c).trans_lt (by linarith only [hn,hc,hdr])

theorem circle_shift_far (hL : 0 < L) (hd : 0 < d) (hdr : d < r) (hsmall : r < L/8)
    {Y : Set ℂ} (hY : ∀ z ∈ Y, 4*r < ‖z‖) :
    let c : ℂ := (↑(√(L^2-r^2)) : ℂ) - ↑(√(L^2-d^2))
    Disjoint ((fun z => z+c) ⁻¹' Y) (ball (0 : ℂ) (4*d)) := by
  intro c
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  have hc : ‖c‖ ≤ (r-d)/4 := circle_center_shift hL hd hdr hsmall
  have hn : ‖z‖ < 4*d := by simpa only [mem_ball,dist_zero_right] using h₂
  have h := hY (z+c) h₁
  linarith only [norm_add_le z c,h,hn,hc,hdr]

theorem circle_shift_keep (hL : 0 < L) (hd : 0 < d) (hdr : d < r) (hsmall : r < L/8)
    {f : Curve} {e : ℝ} (he : 0 < e)
    (hGraph : ∀ z ∈ closedBall (0 : ℂ) d,
      z ∈ sphere (↑(√(L^2-d^2)) : ℂ) L ↔ z.re = f.line d z.im) :
    let a : ℂ := ↑(√(L^2-r^2))
    let b : ℂ := ↑(√(L^2-d^2))
    let c := a-b
    closure (keep f d e) ⊆ (fun z => z+c) ⁻¹' (ball (0 : ℂ) r \ sphere a L) := by
  intro a b c
  have hK : keep f d e ⊆ closedBall (0 : ℂ) d ∩ {z : ℂ | e*d ≤ |z.re-f.line d z.im|} :=
    fun z hz => ⟨ball_subset_closedBall ((Seam.disk d).subset hz.1),hz.2⟩
  have hcl := closure_minimal hK (isClosed_closedBall.inter (isClosed_le continuous_const
    (Complex.continuous_re.sub ((f.continuous_line d).comp Complex.continuous_im)).abs))
  intro z hz
  obtain ⟨hb,hx⟩ := hcl hz
  refine ⟨circle_shift_room hL hd hdr hsmall hb,fun hSphere => ?_⟩
  have hs : z ∈ sphere b L := by
    rw [mem_sphere,dist_eq_norm] at hSphere ⊢
    rwa [show z+c-a = z-b by change z+(a-b)-a = _; abel] at hSphere
  have hGraph' := (hGraph z hb).mp hs
  change e*d ≤ |z.re-f.line d z.im| at hx
  rw [hGraph',sub_self,abs_zero] at hx
  exact (mul_pos he hd).not_ge hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
