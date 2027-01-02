module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Detect the difference of the two clipped real readings on the first physical law, without requiring a uniform lower bound on its atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

variable {Ω : Type} [Fintype Ω] [Fintype I]
    {Q Q' : Model Ω} {P : Kernel Ω I}
    {f g : I → Direction} {a b : I → ℝ}

open Exchange (source)
open Wedge (Matches)
variable {J : Type} [Fintype J] {Y : Kernel Ω J} {F G : J → Direction}
    {A₀ : I → ℝ} {z : J → ℝ} {Z : ℝ}

variable {p : Budget k}

theorem single (h : Signed p Q P Y A₀ u F) (h' : Signed p Q' P Y A₀ v G)
    (hr : Similar Q Q' Y k p.t p.η) (he : Similar Q Q' (Y.join P) k p.t p.η)
    (hu : |value k p.t u-value k p.t v| ≤ p.E/p.M) :
    mass Q Y (readout p F-readout p G) ≤ 22*p.E := by
  have hH := p.sup
  have hd (i : J) : |(readout p F-readout p G) i| ≤ 2*p.H := by
    rw [Pi.sub_apply,two_mul]
    exact (abs_sub ..).trans (add_le_add (h.upper i) (h'.upper i))
  refine (absorb (E := 9*p.E) p.wide h.ring le_rfl (by positivity) hd ?_).trans ?_
  · intro a ha
    have h₁ := h.estimate ha
    have h₂ := h.raw_change h' he hu ha
    have h₃ := h'.estimate ha
    have h₄ := hr.scale hH (a := readout p G*a) (fun i => by
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha i)).trans (h'.upper i))
    rw [abs_sub_comm] at h₃ h₄
    have hp := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      ((abs_add_le _ _).trans (add_le_add h₃ h₄)))
    rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_add_sub_cancel] at hp
    rw [sub_mul,row_sub]
    linarith only [hp,p.small_clip]
  linarith only [p.small_clip]

theorem root_cost (p : Budget k) {a b : Direction} (hu : a*(u*u)=1) (hv : b*(v*v)=1)
    (h₁ : testNorm k p.radius u ≤ 2*coeff 0 u)
    (h₂ : testNorm k p.radius v ≤ 2*coeff 0 v)
    (h₃ : testNorm k p.radius u ≤ p.M) (h₄ : testNorm k p.radius v ≤ p.M)
    (ha : testNorm k p.radius a ≤ p.M) (hb : testNorm k p.radius b ≤ p.M)
    (he : |value k p.t a - value k p.t b| ≤ p.η) :
    |value k p.t u - value k p.t v| ≤ p.E/p.M :=
  le_of_sq_le_sq ((roots p.large p.trunc p.base hu hv h₁ h₂ h₃ h₄ ha hb he).trans p.root)
    (div_nonneg p.nonneg p.bound.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
