module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Transport

/-! Two ways to read reciprocity on an axis. In the continuum
it suffices to have the two-point Ward equation for one velocity at
unit separation. On the lattice, the dilation and the special
conformal map can instead be compared at a common second radius.
Their scalar normalization for a pair of dimension three is the same. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Axis

open Filter Module Terminal UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Jet inducedGroup inducedSpace)
open scoped Topology

variable {ι : Type} [Fintype ι] {n : ℕ} {τ : ℝ}
    {U : Operator ι n} {G : ℕ → ι → ι → Jet ℂ n}

/-- Only the two insertions in the unit-axis correlation are used. -/
def TwoPoint (τ : ℝ) (U : Operator ι n) (G : ℕ → ι → ι → Jet ℂ n) : Prop :=
  let _ := inducedGroup (Jet ℂ n)
  let _ := inducedSpace (Jet ℂ n)
  ∃ (e : Ward.Position) (W : Ward.Kernel (Fin 2) (Column ι n) (Jet ℂ n)),
    e ⬝ᵥ e = 1 ∧
    Ward.Holds (Ward.Velocity.balance e) (LinearMap.toContinuousLinearMap (rate τ U)) W (Ward.pairAt e) ∧
    ∀ u v, ∀ L : Dual ℂ (Jet ℂ n),
      Tendsto (fun s => L (pair (G s) u v)) atTop (𝓝 (L (W (Ward.pairAt e) ![u,v])))

theorem TwoPoint.along (h : TwoPoint τ U G) : Along τ U G := by
  let _ := inducedGroup (Jet ℂ n)
  let _ := inducedSpace (Jet ℂ n)
  obtain ⟨e,W,he,hW,hp⟩ := h
  intro u v L
  have ht := (hp (rate τ U u) v L).sub (hp u (rate τ U v) L)
  have hh : W (Ward.pairAt e) ![rate τ U u,v] = W (Ward.pairAt e) ![u,rate τ U v] :=
    Ward.pair_balance he hW u v
  rw [hh,sub_self] at ht
  simpa only [map_sub] using ht

/-- The same normalized difference quotient has two descriptions.
For the dilation both local logarithmic scales have velocity one.
For the special conformal map fixing the origin the velocities are
zero and two. No separate bound on the difference quotient is used. -/
def TwoRadii (τ : ℝ) (U : Operator ι n) (G : ℕ → ι → ι → Jet ℂ n)
    (r : ℕ → ℝ) (J : ℕ → ι → ι → Jet ℂ n) : Prop :=
  Tendsto r atTop (𝓝 1) ∧ (∀ᶠ s in atTop, 1 < r s) ∧
  ∀ u v, ∀ L : Dual ℂ (Jet ℂ n),
    let d := fun s => (r s - 1)⁻¹ • ((r s ^ 6) • pair (J s) u v - pair (G s) u v)
    Tendsto (fun s => L (d s - (pair (G s) (rate τ U u) v + pair (G s) u (rate τ U v))))
      atTop (𝓝 0) ∧
    Tendsto (fun s => L (d s - 2 • pair (G s) u (rate τ U v))) atTop (𝓝 0)

theorem TwoRadii.along {r : ℕ → ℝ} {J : ℕ → ι → ι → Jet ℂ n}
    (h : TwoRadii τ U G r J) : Along τ U G := by
  intro u v L
  obtain ⟨h₁,h₂⟩ := h.2.2 u v L
  have ht := h₂.sub h₁
  rw [sub_self] at ht
  refine ht.congr fun s => ?_
  rw [← map_sub,sub_sub_sub_cancel_left,two_smul,add_sub_add_right_eq_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Axis
end
