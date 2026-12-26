module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Residual
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Center

/-! The deterministic path inequalities of response/slice (5) and
response/gap (9). Taking the whole torus for H recovers the homogeneous
case. Neither the length of the path nor an absence of loops is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold FixedCenter

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)}
  {φ w : ZMod L.val → ℝ}

/-- A path with the prescribed positive cubic edges. -/
abbrev Walk (L : Side) := Path.Route Prod.fst (Large.target (project L))

theorem cancellation (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (d : ZMod L.val) (P : Walk L) :
    (P.line (mask w d φ))^2 ≤ 8*A^2 * ((n : ℝ)^2 * (∑ x ∈ region H n d, P.legs x) +
      ∑ x ∈ region H n d, ∑ y ∈ region H n d,
        P.visit x * P.visit y * (weight n (radius (y-x)))^2) :=
  line_sq P _ _ A n (potential n w d φ) (fun x y => weight n (radius (y-x)))
    (potential_bound hn hw h d) (step_bound hn hw h d)

theorem pair_le (hn : 0 < n) (h : Band n A H φ) (d : ZMod L.val) (P : Walk L) :
    P.line (mask (a n) d φ) * P.line (mask (c n) d φ) ≤
      8*A^2 * ((n : ℝ)^2 * (∑ x ∈ region H n d, P.legs x) +
      ∑ x ∈ region H n d, ∑ y ∈ region H n d,
        P.visit x * P.visit y * (weight n (radius (y-x)))^2) := by
  have ha := cancellation hn (a_profile L.val hn) h d P
  have hc := cancellation hn (c_profile L.val hn) h d P
  have he : ∀ x y b : ℝ, x^2 ≤ b → y^2 ≤ b → x*y ≤ b := by
    intro x y b hx hy
    nlinarith only [hx, hy, sq_nonneg (x-y)]
  exact he _ _ _ ha hc

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
