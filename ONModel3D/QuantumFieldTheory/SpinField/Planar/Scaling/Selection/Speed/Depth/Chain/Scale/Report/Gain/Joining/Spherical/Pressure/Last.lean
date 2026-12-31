module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Reserve
import Mathlib.Tactic.Linarith

/-! An analytic terminal partition close to one is a one-object
gas. The number of cells in its pressure may be padded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {I X E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Gas I} {S : Finset I} {a : V → I → ℝ} {A : E → I → ℂ}
    {r B C L : ℝ} {n : ℕ} {g : V →L[ℝ] V}
    {U : I → Finset X} {N : X → Finset X} {d : I → ℕ}

namespace Terminal

variable {Z : V → ℝ} {f : E → ℂ} {J : V →L[ℝ] E}


def one : Gas Unit := ⟨fun _ _ => True, fun _ => trivial, fun _ => trivial⟩

theorem partition (x : ℝ) : one.partition (fun _ => x-1) {()} = x := by
  have ht := one.insert_eq (fun _ => x-1) (notMem_empty ())
  rw [one.empty,show one.avoid ∅ {()} = ∅ by simp [Gas.avoid],one.empty] at ht
  simpa only [insert_empty_eq] using ht.trans (by ring : 1 + (x-1)*1 = x)

theorem small {z : ℂ} (h : ‖z-1‖ * exp 1 ≤ 1) :
    one.Small (fun _ => z-1) (fun _ => 1) {()} := by
  refine ⟨fun _ _ => zero_le_one,?_⟩
  intro i _
  have he : one.contact {()} i = {()} := by
    unfold Gas.contact
    exact filter_true_of_mem fun _ _ => trivial
  rw [he,sum_singleton]
  exact h

structure Control (f : E → ℂ) (J : V →L[ℝ] E) (Z : V → ℝ)
    (g : V →L[ℝ] V) (r B C L : ℝ) (n : ℕ) : Prop where
  radius : 0 < r
  count : 0 < n
  nonneg : 0 ≤ B
  volume : 1 ≤ n*B
  contract : ‖J‖ ≤ 1
  real : ∀ x, ‖x‖ ≤ 5*r → f (J x) = (Z x : ℂ)
  zero : Z 0 = 1
  even : ∀ x, Z (g x) = Z x
  analytic : ∀ z, ‖z‖ ≤ 5*r → AnalyticAt ℂ f z
  near : ∀ z, ‖z‖ ≤ 5*r → ‖f z-1‖ * exp 1 ≤ 1
  smooth : Cauchy.price r (3/2*B) ≤ C
  tangent : 2*(3/2*B)/r ≤ L

theorem Control.last (h : Control f J Z g r B C L n)
    {x : V} (hx : ‖x‖ ≤ r+r) : Z x = exp (n * (Real.log (Z x) / n)) := by
  have hu : ‖x‖ ≤ 5*r := by linarith [h.radius]
  have hs := small (h.near _ ((Cauchy.apply_le J h.contract x).trans hu))
  have hw : one.Small (fun _ => Z x-1) (fun _ => 1) {()} :=
    hs.mono fun _ _ => by rw [h.real _ hu,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real]
  have hp := hw.positive
  rw [partition] at hp
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.count.ne'),Real.exp_log hp]

end Terminal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
