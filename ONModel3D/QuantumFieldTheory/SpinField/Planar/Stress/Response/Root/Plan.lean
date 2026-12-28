module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Represent

/-! Integrating the local Taylor expansion over the rooted plan. The
same random offset and the same measurement law are used in all terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology ContDiff


variable {P : Grid.Plan} {ν : Grid.Law} {a B D M h C : ℝ} {r : ℕ}
    {e : P.Ω → Point 2} {v : Point 2 → Point 2} {o : Point 2}

def residualWeights (P : Grid.Plan) (e : P.Ω → Point 2) (h : ℝ) (o : Point 2)
    (v : Point 2 → Point 2) (t : P.Ω) : Weight P.I :=
  correction v (P.data t) h o (e t)

def fullWeights (P : Grid.Plan) (e : P.Ω → Point 2) (h : ℝ) (o : Point 2)
    (ψ : RealTest) (t : P.Ω) : Weight P.I :=
  exactWeight ψ (P.data t) h o (e t)

theorem smooth_quadratic (v : Point 2 → Point 2) (o : Point 2) :
    ContDiff ℝ ∞ (Flux.quadratic v o) := by
  unfold Flux.quadratic
  fun_prop

theorem smooth_remainder (hv : ContDiff ℝ ∞ v) (o : Point 2) :
    ContDiff ℝ ∞ (Flux.remainder v o) := by
  have h := smooth_quadratic v o
  unfold Flux.remainder Flux.affine
  fun_prop

theorem correction_integrable {k : ℕ}
    (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hh : 0 < h) (hm : Measurable e) (he : ∀ t, ‖e t‖ ≤ h)
    (hC : 0 ≤ C) (hv : ContDiff ℝ ∞ v)
    (hb : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2 * (h*M)) C k) :
    WeightIntegrable P ν M (residualWeights P e h o v) :=
  weight_integrable hp ha hB hM (by positivity : 0 ≤ 50000 * C * 2 ^ (k+3) * (h*M)^k)
    (fun t => correction_bound (hp.regular t).center hh hM (he t) hC hb)
    (measurable_correction hp.measurable hm hv h o)

theorem raw_expansion (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hh : 0 < h) (hm : Measurable e) (he : ∀ t, ‖e t‖ ≤ h)
    (hs : 2 * (h*M) ≤ 1/4) (u : Test) (ℓ K : ℝ) (o : Point 2) :
    let V := Flux.field (velocity u.stream)
    let read := raw ν ℓ M K P.law P.data
    read (fullWeights P e h o u.stream) =
      read (weights P (Stress.strain (velocity u.stream) o)) +
      read (residualWeights P e h o (Flux.quadratic V o)) +
      read (residualWeights P e h o (Flux.remainder V o)) := by
  obtain ⟨L, hL⟩ := Flux.regular_stream u
  have hC := hL.pos
  have h₀ := weights_integrable hp ha hB hM (Stress.strain (velocity u.stream) o)
  have h₁ := correction_integrable hp ha hB hM hh hm he (by positivity : 0 ≤ 24 * L)
    (smooth_quadratic _ o) (hL.quadratic_bound o (by positivity))
  have h₂ := correction_integrable hp ha hB hM hh hm he (by positivity : 0 ≤ 24 * L)
    (smooth_remainder hL.smooth o) (hL.remainder_bound o (by positivity))
  dsimp only
  rw [← raw_add h₀ h₁, ← raw_add (h₀.add h₁) h₂]
  apply raw_congr
  intro t n _ i hi b
  exact split u.stream (hp.regular t).center hh hM (he t) hs o hi b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
