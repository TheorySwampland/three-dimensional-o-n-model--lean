module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Square

/-! The conditional drift of a visible polynomial is `H - m g` with the notation of
uniform-phase-diagram/center/sign.md, lines 66–78. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_mul ev_X ev_add ev_sub ev_sum ev_C
  ev_neg continuous_ev evC evC_apply rot_visible visible_pderiv weight_apply)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V ψ : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

theorem drift_action (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) : drift a c (hiddenPoly a A + V) ψ =
      height a c (grad ψ) - loadPoly a c * ∑ j, X (j, a) * gain a A V (grad ψ) j := by
  let w := grad ψ
  have h1 (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ) +
        loadPoly a c * pderiv (i, k) ψ * rot a k (Pi.single i 1) (hiddenPoly a A + V) =
      -(C (c i) * (X (i, k) * w i k)) +
        loadPoly a c * (X (i, a) * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) V)) -
          loadPoly a c * (loadPoly a (A i) * (X (i, k) * w i k)) := by
    have hk' := (mem_outside.mp hk).1
    have hw : rot a k (Pi.single i 1) (w i k) = X (i, a) * pderiv (i, k) (w i k) :=
      rot_visible hk'.symm i (grad_visible hψ i k i).1
    change rot a k (Pi.single i 1) (loadPoly a c * w i k) +
      loadPoly a c * w i k * rot a k (Pi.single i 1) (hiddenPoly a A + V) = _
    rw [Derivation.leibniz, map_add, hw, rot_loadPoly i hk', rot_hiddenPoly hs i hk',
      rot_visible hk'.symm i (hV i).1, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : ∑ j, X (j, a) * gain a A V w j =
      ∑ i, ∑ k ∈ outside a a, X (i, a) * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) V) -
        ∑ i, ∑ k ∈ outside a a, loadPoly a (A i) * (X (i, k) * w i k) := by
    simp only [gain, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    refine congrArg _ ?_
    have e (j : I) : X (j, a) * ∑ m, C (A j m) * ∑ l ∈ outside a a, X (m, l) * w m l =
        ∑ m, X (j, a) * (C (A j m) * ∑ l ∈ outside a a, X (m, l) * w m l) := Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [loadPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
  change _ = height a c w - loadPoly a c * ∑ j, X (j, a) * gain a A V w j
  rw [h2, drift, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => h1 i k hk, height]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_sub,
    Finset.mul_sum]
  ring

theorem average_action (hV : V ∈ visible I a a) (σ : I → Spin N) :
    averageC a (Projection.weight (hiddenPoly a A + V)) σ =
      mass A (hidden a σ) * Real.exp (ev V σ) := by
  change (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ,
    Real.exp (ev (hiddenPoly a A + V) (flip a ε σ)) = _
  have h (ε : I → ℤˣ) : Real.exp (ev (hiddenPoly a A + V) (flip a ε σ)) =
      Real.exp (energy A (switch ε (hidden a σ))) * Real.exp (ev V σ) := by
    rw [ev_add, ev_hiddenPoly, hidden_flip, blind_ev hV ε σ, Real.exp_add]
  simp only [h, ← Finset.sum_mul, mass, spread, mul_assoc]

/-- The operator of center/sign.md at a visible configuration. -/
def slant (a : Fin N) (A : I → I → ℝ) (c : I → ℝ) (V ψ : Poly I N) (σ : I → Spin N) : ℝ :=
  ev (height a c (grad ψ)) σ -
    (∑ j, first A c j (hidden a σ) * ev (gain a A V (grad ψ) j) σ) / mass A (hidden a σ)

theorem flux_action (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) (σ : I → Spin N) :
    flux a c (hiddenPoly a A + V) ψ σ = slant a A c V ψ σ := by
  let H := ev (height a c (grad ψ)) σ
  let g (j : I) := ev (gain a A V (grad ψ) j) σ
  let x := hidden a σ
  have hH : height a c (grad ψ) ∈ visible I a a := height_visible (grad_visible hψ)
  have hg (j : I) : gain a A V (grad ψ) j ∈ visible I a a := gain_visible hV (grad_visible hψ) j
  have h1 (ε : I → ℤˣ) : ev (drift a c (hiddenPoly a A + V) ψ) (flip a ε σ) *
      Real.exp (ev (hiddenPoly a A + V) (flip a ε σ)) =
      Real.exp (ev V σ) * (H * Real.exp (energy A (switch ε x)) - ∑ j, g j * (switch ε x j *
        (load c (switch ε x) * Real.exp (energy A (switch ε x))))) := by
    have e1 : ev (∑ j, X (j, a) * gain a A V (grad ψ) j) (flip a ε σ) =
        ∑ j, switch ε x j * g j := by
      rw [ev_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [ev_mul, ev_X, blind_ev (hg j) ε σ, flip_hidden]
        rfl
    rw [drift_action hs hV hψ, ev_sub, ev_mul, e1, blind_ev hH ε σ, ev_loadPoly, ev_add,
      ev_hiddenPoly, hidden_flip, blind_ev hV ε σ, Real.exp_add]
    have e2 : ∑ j, g j * (switch ε x j * (load c (switch ε x) *
        Real.exp (energy A (switch ε x)))) = load c (switch ε x) * (∑ j, switch ε x j * g j) *
          Real.exp (energy A (switch ε x)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    ring
  have h2 : averageC a (evC (drift a c (hiddenPoly a A + V) ψ) *
      Projection.weight (hiddenPoly a A + V)) σ =
        Real.exp (ev V σ) * (H * mass A x - ∑ j, g j * first A c j x) := by
    change (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ,
      ev (drift a c (hiddenPoly a A + V) ψ) (flip a ε σ) *
        Real.exp (ev (hiddenPoly a A + V) (flip a ε σ)) = _
    simp only [h1, first_eq, mass, spread]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, mul_left_comm _ (Fintype.card (I → ℤˣ) : ℝ)⁻¹]
    ring
  have h3 : mass A x ≠ 0 := (mass_pos x).ne'
  have h4 := (Real.exp_pos (ev V σ)).ne'
  have h5 : ∑ j, first A c j x * g j = ∑ j, g j * first A c j x :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  change (averageC a (Projection.weight (hiddenPoly a A + V)) σ)⁻¹ * averageC a (evC (drift a c
    (hiddenPoly a A + V) ψ) * Projection.weight (hiddenPoly a A + V)) σ =
      H - (∑ j, first A c j x * g j) / mass A x
  rw [h2, average_action hV, h5]
  change (mass A x * Real.exp (ev V σ))⁻¹ * _ = _
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
