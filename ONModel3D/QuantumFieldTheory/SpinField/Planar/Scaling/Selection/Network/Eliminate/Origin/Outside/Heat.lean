module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Heat.Approx

/-! Positive heat time carries bounded finite-readout approximants
into the physically realized whole-plane sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory
open Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

theorem heat_of_approx (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    (x : Ultra.sections (Plane.family ν)) (happrox : Approximation U t x)
    {s : ℝ} (hs : 0 < s) :
    ∃ y, Plane.toWhole hν hW ht y =
      Ultra.operator U (Plane.wholePower (Plane.step hν) (Plane.step_norm hν) (Plane.count t s))
        (Ultra.vector U x) := by
  let F := Plane.nested U W
  let hF := Plane.nested_le U hW
  let J := Plane.toWhole hν hW ht
  let E := Plane.embed hν hF
  let z : ℂ := (s : ℂ) * Complex.I
  let T := (Plane.clock hν t).evolution F z
  let v := Ultra.operator U (Plane.wholePower (Plane.step hν) (Plane.step_norm hν) (Plane.count t s))
    (Ultra.vector U x)
  have hv : E v = T (E (Ultra.vector U x)) := (Plane.clock_embed hν hF ht hs _).symm
  have hz : 0 ≤ z.im := by simpa [z] using hs.le
  have hT : ‖T‖ ≤ 1 := (Plane.clock hν t).evolution_bound F hz
  have hclosed : IsClosed (Set.range J) := J.isometry.isClosedEmbedding.isClosed_range
  change v ∈ Set.range J
  rw [← hclosed.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨P,X,hP,hX,hclose⟩ := finite_approximation hν hW x happrox (ε/2) (half_pos hε)
  let o := Plane.origin hν hF ht
  let y := Plane.time hν hF ht z (Plane.observe hν hF ht X o)
  have hy : E (J y) = T (Ultra.operator F X (Ultra.vector F Wave.state)) := by
    change Plane.embed hν hF (Plane.toWhole hν hW ht y) = _
    rw [Plane.embed_toWhole]
    have he := Plane.observe_heat hν hF ht hs X o hP hX
    rw [Plane.realize_origin] at he
    exact he.symm
  refine ⟨J y,⟨y,rfl⟩,?_⟩
  rw [dist_comm,← E.dist_map,hy,hv,dist_eq_norm,← map_sub]
  calc
    _ ≤ ‖T‖ * ‖Ultra.operator F X (Ultra.vector F Wave.state) - E (Ultra.vector U x)‖ :=
      T.le_opNorm _
    _ ≤ ε/2 :=
      (mul_le_of_le_one_left (norm_nonneg _) hT).trans hclose
    _ < ε := half_lt_self hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
