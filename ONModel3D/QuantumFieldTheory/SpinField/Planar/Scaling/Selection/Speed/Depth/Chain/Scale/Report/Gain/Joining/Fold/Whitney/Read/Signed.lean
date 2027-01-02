module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed clipped observation is compared to the measured mark multiplied by its own two-site normalization. No joint inverse is formed. -/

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

structure Signed (p : Budget k) (Q : Model Ω) (P : Kernel Ω I) (Y : Kernel Ω J)
    (a : I → ℝ) (u : Direction) (F : J → Direction) : Prop where
  marker : ∀ i, |a i| ≤ p.Z
  size : testNorm k p.radius u ≤ p.M
  control : ∀ i, testNorm k p.radius (F i) ≤ p.H
  ring : Q.Faithful Y k p.radius (1/2) p.η
  joint : Q.Faithful (Y.join P) k p.radius (1/2) p.η
  tested : Matches Q Y k p.radius F (source Q P (fun i => C (a i)*u) Y) p.E

def readout (p : Budget k) (F : J → Direction) := fun i => value k p.t (F i)

namespace Signed
variable (h : Signed p Q P Y A₀ u F)
include h

theorem upper (i : J) : |readout p F i| ≤ p.H :=
  (bound p.wide k p.t _).trans (h.control i)

theorem marked (hz : ∀ i, |z i| ≤ 1) :
    |row Q (Y.join P) k p.t (label A₀ z)| ≤ p.M :=
  (bound p.wide k p.t _).trans
    ((norm_bound h.joint (by norm_num) p.cheap p.lower.le (label_le h.marker hz)).trans p.scale)

theorem estimate (hz : ∀ i, |z i| ≤ 1) :
    |row Q Y k p.t (readout p F*z) -
      row Q (Y.join P) k p.t (label A₀ z)*value k p.t u| ≤ 3*p.E := by
  have hh := forecast p.wide h.ring h.joint (by norm_num) p.cheap p.lower.le
    h.marker h.size h.control h.tested hz
  have hx := (mul_le_mul p.trunc
    (mul_le_mul_of_nonneg_right p.scale p.bound.le)
    (mul_nonneg (mul_nonneg (by norm_num) p.lower.le) p.bound.le) p.error).trans p.small_pair
  exact hh.trans (by linarith only [hx,p.loss_le])

theorem raw_change (h' : Signed p Q' P Y A₀ v G)
    (he : Similar Q Q' (Y.join P) k p.t p.η) (hu : |value k p.t u-value k p.t v| ≤ p.E/p.M)
    (hz : ∀ i, |z i| ≤ 1) :
    |row Q (Y.join P) k p.t (label A₀ z)*value k p.t u -
      row Q' (Y.join P) k p.t (label A₀ z)*value k p.t v| ≤ 2*p.E := by
  let a := row Q (Y.join P) k p.t (label A₀ z)
  let b := row Q' (Y.join P) k p.t (label A₀ z)
  have h₁ := mul_le_mul (h.marked hz) hu (abs_nonneg _) p.bound.le
  rw [← abs_mul,mul_div_cancel₀ _ p.bound.ne'] at h₁
  have h₂ := mul_le_mul (he.scale p.lower (label_le h.marker hz))
    ((bound p.wide k p.t _).trans h'.size) (abs_nonneg _) (mul_nonneg p.lower.le p.error)
  rw [← abs_mul,mul_comm p.Z] at h₂
  change |a * value k p.t u - b * value k p.t v| ≤ _
  rw [show a * value k p.t u - b * value k p.t v =
    a*(value k p.t u-value k p.t v)+(a-b)*value k p.t v by ring,two_mul]
  exact (abs_add_le ..).trans (add_le_add h₁ (h₂.trans p.small_mark))

end Signed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
