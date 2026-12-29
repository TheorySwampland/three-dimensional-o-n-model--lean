module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.LocalizedPair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Irreducible
import Mathlib.Tactic.NormNum

/-! Half-radius recovery lets the finite covariance on two unit discs test the global commutant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Filter Metric Real Set UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open Light (Index Patch)
open Light.Ultra Light.Recover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ω : ℕ → Circle × ℂ}

private theorem half_margin (hV : (V : Filter Index) ≤ Light.mesh U) (z : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
      ∀ a ∈ Contact.test t ω (ball z (1/2)) p.1 p.2.1, ∀ b,
        ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ →
          b ∈ Contact.test t ω (ball z 1) p.1 p.2.1 := by
  have hsub : closure (ball z (1/2)) ⊆ ball z 1 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨δ,hδ,h⟩ := Contact.fixed_margin (t := t) (ω := ω) (U := U)
    isOpen_ball (window_ball z 1) hsub
  refine ⟨δ,hδ,(Light.eventually_mesh.mpr ?_).filter_mono hV⟩
  exact h.mono fun _ hi => .of_forall fun n => .of_forall fun _ => hi n

/-- Finite covariance between two unit windows controls the entire planar
commutant using the same representation on both inner discs. -/
theorem irreducible_of_window (hΩ : ‖Ω‖ = 1) (hc : Cyclic (planeNet N univ) Ω)
    (ho : Notch.Outer (planeNet N)) (hV : (V : Filter Index) ≤ Light.mesh U)
    (hLoc : ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
      ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V Light.Wave.state ∧
      ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
        (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V, ∀ a ∈ Contact.test t ω A p.1 p.2.1, ∀ b,
          ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
        Localized V W P (planeNet N A))
    (hω : ∀ i, (ω i).2 ∈ cell)
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 2 < L ∧
      let P := Contact.test t ω (ball (0 : ℂ) 1)
      let Q := Contact.test t ω (ball (L : ℂ) 1)
      (∀ᶠ i : Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Plane.layer i.2.1) ∧
      (∀ᶠ i : Index in V, P.remove Q i.1 i.2.1 = Q i.1 i.2.1) ∧ CovBound V P Q ε) :
    ∀ a ∈ (planeNet N univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  obtain ⟨W,hW,hlocal⟩ := hLoc ω hω
  apply irreducible_of_localized hΩ hc ho hV
  intro ε hε
  obtain ⟨L,_,hFit,hRemove,hbound⟩ := hcov ε hε
  let A := ball (0 : ℂ) (1/2)
  let B := ball (L : ℂ) (1/2)
  let P := Contact.test t ω (ball (0 : ℂ) 1)
  let Q := Contact.test t ω (ball (L : ℂ) 1)
  have hr : 0 < (1/2 : ℝ) := by norm_num
  refine ⟨A,B,P,Q,W,isOpen_ball,nonempty_ball.mpr hr,isOpen_ball,nonempty_ball.mpr hr,
    hFit,hW,?_,?_,hbound⟩
  · exact hlocal isOpen_ball (window_ball _ _) P (half_margin hV 0)
  · obtain ⟨δ,hδ,hmargin⟩ := half_margin (t := t) (ω := ω) hV (L : ℂ)
    refine hlocal isOpen_ball (window_ball _ _) (P.remove Q) ⟨δ,hδ,?_⟩
    filter_upwards [hmargin,hRemove] with p hp he a ha b hb
    rw [he]
    exact hp a ha b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
