module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Seven circles contain every relevant boundary of a clipped
step. Their fourth-power clearance holds at every preparation
scale chosen below the radial thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (Strip Step Panel point angle)
open Refined.Piece (Edge edge)
open Refined.Clearance (Family)
open scoped ComplexConjugate

variable {u p q s w a t b r R : ℝ} {z y : ℂ} {k n j : ℕ}
    {K : Finset (ℂ × ℝ)}

def annulus (p q : ℝ) : Finset (ℂ × ℝ) := {(0,p),(0,q)}

def list (k n j : ℕ) (p q R : ℝ) :=
  windows k n j R ∪ (annulus p q ∪ turns (angle k n j) (Fan.width k n))

theorem annulus_radius (h : Strip p q u) (hr : (z,r) ∈ annulus p q) :
    r ∈ Icc (3/4:ℝ) 1 := by
  simp only [annulus,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hr
  rcases hr with hr|hr <;> constructor <;>
    linarith only [hr.2,h.inside,h.order,h.outside,h.narrow]

theorem family (h : Strip p q u) (hg : p+u/4 ≤ q) (hR : R ∈ Icc (128:ℝ) 129)
    (hk : 0 < k) (hj : j < count k n) (hw : Fan.width k n ≤ 1/10000)
    (hs : s^4 ≤ u/4) (ht : 16*u ≤ Fan.width k n) :
    Family (list k n j p q R) s 20 7 ∧ ∀ i ∈ list k n j p q R, i.2 ≤ 4 := by
  have hp : s^4 ≤ Fan.width k n / 4 := by linarith only [hs,ht,h.positive]
  have h₀ : Family (annulus p q) s 20 2 := by
    unfold annulus
    apply pair
    · constructor <;> dsimp <;> linarith only [hs,h.narrow,h.inside,h.order,h.outside]
    · constructor <;> dsimp <;> linarith only [hs,h.narrow,h.inside,h.order,h.outside]
    apply low
    dsimp
    linarith only [hs,hg]
  have h₁ := angular hk hj (by linarith only [hw]) hp
  have h₂ := window_pair (j := j) hk hR hw (by linarith only [hp,Fan.positive hk n] : s^4 ≤ _)
  have h₃ : (5:ℝ)/4 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₄ : √(2:ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  constructor
  · refine join h₂ (join h₀ h₁ ?_) ?_
    · rintro ⟨x,a⟩ hx ⟨y,b⟩ hy
      apply low
      exact (show a+s^4 ≤ b by linarith only [hp,hw,(annulus_radius h hx).2,turns_radius hy,h₃])
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy
    have ha := windows_radius hk hR hw hx
    apply low
    change a+s^4 ≤ b
    rcases Finset.mem_union.mp hy with hy|hy
    · linarith only [hp,hw,ha,(annulus_radius h hy).1]
    linarith only [hp,hw,ha,h₃,turns_radius hy]
  rintro ⟨x,a⟩ hx
  change a ≤ 4
  rcases Finset.mem_union.mp hx with hx|hx
  · linarith only [windows_radius hk hR hw hx]
  rcases Finset.mem_union.mp hx with hx|hx
  · linarith only [(annulus_radius h hx).2]
  exact (turns_radius hx).trans_le h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
