module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Approach

/-! Use the response of the larger interval without changing the base
rows or any coefficient. Restriction preserves both the moving equations
and all trajectory comparisons on the smaller interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Reference Meet Meet.Posterior Meet.Resolvent

variable {ι E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {n n' : ι → ℕ} {b : Base ι E F}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}
    {m : F →L[ℝ] ℝ} {D : F →L[ℝ] X}

theorem Reference.Compare.Response.narrow (h : Compare.Response l n b m D r)
    (hn : ∀ᶠ s in l, n' s ≤ n s) : Compare.Response l n' b m D r := by
  refine ⟨h.growth,?_,h.zero,h.pin,h.center,h.limit,h.equation,?_⟩
  · filter_upwards [h.tangent,hn] with s hs ht i hi
    exact hs i (hi.trans ht)
  intro a y v p ha hlarge
  exact h.trajectory a y v p ha fun j => ((hlarge j).and hn).mono fun _ hs => hs.1.trans hs.2

namespace Speed.Depth.Radial.Magnetic.Actual.Label

theorem Exact.narrow (h : Exact l n b r) (hn : ∀ᶠ s in l, n' s ≤ n s) : Exact l n' b r := by
  filter_upwards [h,hn] with s hs ht i hi hj
  exact hs i (hi.trans ht) (hj.trans ht)

end Speed.Depth.Radial.Magnetic.Actual.Label

namespace Layer.Word

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {B : Reading.Tests A E} {t : Base ι F (E →L[ℝ] ℝ)}
    {z : ι → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {H : FormalMultilinearSeries ℝ F F} {L : Transform F (E →L[ℝ] ℝ)}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}

theorem Approach.narrow (h : Approach l n t Z₀ H L Q u₀) (hn : ∀ᶠ s in l, n' s ≤ n s) :
    Approach l n' t Z₀ H L Q u₀ := by
  obtain ⟨δ,hδ,he⟩ := h.linear
  refine ⟨h.law,h.constant,h.higher,h.embed,h.forward,h.posterior,h.limits,δ,hδ,?_⟩
  filter_upwards [he,hn] with s hs ht
  exact ⟨hs.1,fun i hi => hs.2 i (member.mpr ((member.mp hi).trans ht))⟩

end Layer.Word

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
