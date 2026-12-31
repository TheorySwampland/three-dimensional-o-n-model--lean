module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Activity
import Mathlib.Tactic.Positivity

/-! On real source inputs the ordered scalar logarithm agrees
with real pressure. This gives the exact factor needed by the
real trajectory estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X Y A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)}
    {φ : A →ₗ[ℂ] ℂ} {ψ : B →ₗ[ℂ] ℂ}

namespace Registration

variable {F : Gas (Atom I)} {rank : I → ℕ}
    {U : I → Finset Y} {N : Y → Finset Y} {d : I → ℕ} {b : ℝ}
    {a : I → ℝ} {V : I → A}

theorem factor (r : Registration (blocks F) (Translation.Vacuum.next F G S) H T J)
    (h : Local G S U N d b (fun i => (a i:ℂ)))
    (hr : Set.InjOn rank ↑S) (hf : Tracks G F)
    {W : J → A}
    (he : Exchange (blocks F) (Translation.Vacuum.next F G S)
      (activity G rank S (fun i => (a i:ℂ)) V) (r.original W) φ)
    {V' : Finset X → B}
    (hy : ∀ c ∈ (blocks H).families T, φ (∏ i ∈ c, r.result W i) = ψ (∏ i ∈ c, V' i))
    {n : ℕ} (hn : 0 < n) :
    (φ (G.partition V S)).re =
      Real.exp (n * (G.pressure a S / n)) * (ψ ((blocks H).partition V' T)).re := by
  have hs := h.reserve.small
  have hs' : G.Small a (fee U d (fun i => (a i:ℂ))) S :=
    hs.mono fun i _ => by simp
  rw [r.transfer h hr hf he hy,Logarithm.agreement hr hs',
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),← Complex.ofReal_exp,
    Complex.re_ofReal_mul]

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
