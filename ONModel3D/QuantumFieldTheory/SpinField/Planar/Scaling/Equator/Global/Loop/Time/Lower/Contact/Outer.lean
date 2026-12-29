module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Result

/-! The upper estimate on the same mesh as the moving disk probes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}

/-- Lower recovery makes the outer mutual information integral finite. The
matrix estimators and their strict upper bound use the same box and digit mesh. -/
theorem outer_lt (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (h : Recovery Ω M t U)
    (ht : Tendsto t U atTop) {R T : Set ℂ} {r C p : ℝ} (hT : IsOpen T)
    (hw : Sweep.Window T) (hr : 0 < r) (hd : Disjoint (closure T) (closedBall 0 r))
    (hp : 1 < p) (hC : 0 ≤ C)
    (hs : ∀ᶠ j in Light.mesh U, Soft (Light.Patch.joint (test t ω R) (center t x ω) j)
      (Mutual.product (Light.Patch.joint (test t ω R) (center t x ω) j)) C p)
    (hTest : Test (Light.mesh U) (Light.Patch.joint (test t ω R) (center t x ω))
      (resolvent Ω (M T) (M (ball 0 r))))
    {y : ℝ} (hy : mutualInfo Ω (M (ball 0 r)) (M T) < y) :
    ∀ᶠ j in Light.mesh U, Light.Patch.cost (test t ω R) (center t x ω) j < y := by
  have ha := hm.locality (hd.mono subset_closure ball_subset_closedBall)
  rw [← mutual_swap hΩ ha] at hy
  exact eventually_lt hΩ (Light.Patch.positive _ _) (Light.Patch.normalized _ _)
    hp hC hs hTest (h.finite hΩ ht hT hw hr hd) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
