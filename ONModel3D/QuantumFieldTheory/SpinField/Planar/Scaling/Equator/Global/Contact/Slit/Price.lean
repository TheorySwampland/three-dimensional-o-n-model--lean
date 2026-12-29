module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Local
import Mathlib.Tactic.Linarith

/-! Compare the original two buffers of the upper slit test to the
disk and its complement inside the shoulder frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

namespace Slit

open Arm.Opening Arm.Buffer
variable {S : Finset Sweep.Site → ℝ} {r l s p p₀ C α : ℝ}

theorem upper (h : Submodular S) (hc : Local S α p₀ C)
    (hr : 0 < r) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hs : 0 < s) (hu : s ≤ 1/65536)
    (h₁ : s ≤ l/1024) (h₂ : s ≤ p*l) (e : ℝ) :
    price S (top r (s^2/4) e) (D r \ prior r (s^2/4) e) (cap r l) ≤ C*p^α := by
  let X := top r (s^2/4) e
  let A := {z : ℂ | z.im < Graph.arc r z.re}
  let P := Shoulder.box ⟨0,r⟩ (l*r/128) (2*(l*r/2))
  have ha : Shoulder.Cut (Graph.arc r) A :=
    ⟨measurableSet_lt Complex.measurable_im ((Graph.measurable_arc r).comp Complex.measurable_re),
      fun _ h => h,fun _ h => le_of_lt h⟩
  have hw : Sweep.Window P := Shoulder.window_box ..
  have hx : Sweep.Window X := window_top ..
  refine le_trans ?_ (hc hp (frame hr hl hl') ha (test hr hl hs hu h₁ h₂ e))
  rw [Shoulder.fee_eq]
  have h₃ : (P ∩ A) \ X ⊆ D r \ prior r (s^2/4) e := by
    rintro z ⟨⟨hz,ha'⟩,hn⟩
    have hy := (inside hr hl hl' hz).1
    exact ⟨(lower hr hy).mpr ha',fun ha'' => hn ⟨ha'',hy⟩⟩
  have h₄ : (P \ A) \ X ⊆ cap r l := by
    rintro z ⟨⟨hz,ha'⟩,_⟩
    obtain ⟨hy,hz'⟩ := inside hr hl hl' hz
    exact ⟨hz',fun h => ha' ((lower hr hy).mp h)⟩
  have h₅ : Disjoint X (D r \ prior r (s^2/4) e) :=
    disjoint_left.mpr fun _ h h' => h'.2 h.1
  have h₆ : Disjoint X (cap r l) :=
    disjoint_left.mpr fun _ h h' => h'.2 h.1.2.1
  exact add_le_add
    (forward h hx ((Shoulder.inside hw ha.measurable).sdiff hx)
      ((window_D ..).sdiff (window_prior ..)) h₃ h₅)
    (forward h hx ((Shoulder.outside hw ha.measurable).sdiff hx)
      (window_cap ..) h₄ h₆)

theorem bound (h : Submodular S) (hc : Local S α p₀ C)
    (hr : 0 < r) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hp : p ∈ Ioc (0:ℝ) p₀) (hs : 0 < s) (hu : s ≤ 1/65536)
    (h₁ : s ≤ l/1024) (h₂ : s ≤ p*l) (e : ℝ) :
    price S (prior r (s^2/4) e) (seam r e ∪ rest r (s^2/4) e) (cap r l) ≤
      2*(C*p^α) := by
  have ha : s^2/4 ≤ 1/8 := by nlinarith only [hs,hu]
  exact (prior_bound h hr ha l e).trans
    (mul_le_mul_of_nonneg_left (upper h hc hr hl hl' hp hs hu h₁ h₂ e) zero_le_two)

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
