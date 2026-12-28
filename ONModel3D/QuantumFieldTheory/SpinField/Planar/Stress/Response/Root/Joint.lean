module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Initial

/-! Joint integrability of the centered exact local chain under the
Palm law and the spin prior. Only included tuples are used, so the
edge cutoff needs no continuity assertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology ContDiff


variable {P : Grid.Plan} {ν : Grid.Law} {a B D M h L : ℝ} {r : ℕ}
    {e : P.Ω → Point 2} {V W : P.Ω → Weight P.I}

/-- Joint and sectionwise integrability of the centered local reading. -/
structure Joint (P : Grid.Plan) (ν : Grid.Law) (M : ℝ) (V : P.Ω → Weight P.I) : Prop where
  sections : WeightIntegrable P ν M V
  joint : Integrable (fun p : P.Ω × SpinConfiguration 2 =>
    Grid.centered ν (root ν M (V p.1) (P.data p.1)) p.2) (P.law.toMeasure.prod ν.toMeasure)

theorem joint_of_bounds (hp : P.Valid ν M a B D r)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ t, Bounded (P.data t) M L (V t))
    (hm : ∀ n i b, Measurable fun t => V t n i b) : Joint P ν M V :=
  ⟨weight_integrable hp ha hB hM hL hw hm,
    (centered_joint P.law hp.measurable hp.regular ha hB hM hL hw hm
      (p := 1) le_rfl (Or.inl rfl)).1.integrable (by norm_num)⟩

theorem Joint.add (hv : Joint P ν M V) (hw : Joint P ν M W) : Joint P ν M (V + W) := by
  refine ⟨hv.sections.add hw.sections, ?_⟩
  exact (hv.joint.add hw.joint).congr (.of_forall fun p =>
    (hv.sections.add_centered hw.sections p.1 p.2).symm)

theorem Joint.congr (hv : Joint P ν M V)
    (he : ∀ t, ∀ n ≤ 3, ∀ i, Grid.Included (P.data t) M n i → ∀ b, V t n i b = W t n i b) :
    Joint P ν M W := by
  have hr (t : P.Ω) := root_congr (he t) ν
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t σ
    refine (hv.sections.noise t σ).congr (.of_forall fun ξ => ?_)
    exact congrArg₂ (· + ·) (chain_congr (he t) ν _ 2 (by norm_num))
      (chain_congr (he t) ν _ 3 le_rfl)
  · intro t
    rw [← hr]
    exact hv.sections.state t
  · intro σ
    simp only [← hr]
    exact hv.sections.plan σ
  · simp only [← hr]
    exact hv.joint

theorem weights_joint (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (A : Tensor) : Joint P ν M (weights P A) := by
  let C := ∑ i, ∑ j, |A i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he (i j) : |A i j| ≤ C := by
    apply le_trans (Finset.single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact joint_of_bounds hp ha hB hM (show 0 ≤ 180 * C by positivity)
    (fun t => bounded_affine (hp.regular t).center hM hC he) (measurable_affine hp.measurable A)

theorem correction_joint {k : ℕ} {C : ℝ} {o : Point 2} {v : Point 2 → Point 2}
    (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hh : 0 < h) (hm : Measurable e) (he : ∀ t, ‖e t‖ ≤ h)
    (hC : 0 ≤ C) (hv : ContDiff ℝ ∞ v)
    (hb : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2 * (h*M)) C k) :
    Joint P ν M (residualWeights P e h o v) :=
  joint_of_bounds hp ha hB hM (by positivity : 0 ≤ 50000 * C * 2 ^ (k+3) * (h*M)^k)
    (fun t => correction_bound (hp.regular t).center hh hM (he t) hC hb)
    (measurable_correction hp.measurable hm hv h o)

theorem full_joint (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hh : 0 < h) (hm : Measurable e) (he : ∀ t, ‖e t‖ ≤ h)
    (hs : 2 * (h*M) ≤ 1/4) (u : Test) (o : Point 2) :
    Joint P ν M (fullWeights P e h o u.stream) := by
  obtain ⟨L, hL⟩ := Flux.regular_stream u
  have hC := hL.pos
  have h₀ := weights_joint hp ha hB hM (Stress.strain (velocity u.stream) o)
  have h₁ := correction_joint hp ha hB hM hh hm he (by positivity : 0 ≤ 24 * L)
    (smooth_quadratic _ o) (hL.quadratic_bound o (by positivity))
  have h₂ := correction_joint hp ha hB hM hh hm he (by positivity : 0 ≤ 24 * L)
    (smooth_remainder hL.smooth o) (hL.remainder_bound o (by positivity))
  refine ((h₀.add h₁).add h₂).congr ?_
  intro t n _ i hi b
  exact (split u.stream (hp.regular t).center hh hM (he t) hs o hi b).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
