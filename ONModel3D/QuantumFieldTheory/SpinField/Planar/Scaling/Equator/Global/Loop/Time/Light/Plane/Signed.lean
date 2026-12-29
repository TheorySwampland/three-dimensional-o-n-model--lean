module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Whole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

/-! # From whole-plane signed tests to tests on the nested physical sector -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  {t : ℕ → ℝ} {s : ℝ} {X Y : operators Wave.Layer}

/-- A whole-plane signed test passes to the microscopic representatives of the physical vectors
when the local and exterior readings are separated on almost every row. -/
theorem tested_of_whole (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) (hs : 0 < s)
    (hsep : ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B ∧ Edge.rowOutside W Y i B)
    (h : ∀ (u v : sections (family ν)) (odd : Bool),
      Frequency.Vanishes (fun _ => step hν) U (fun i => Real.exp (t i) / 2) s
        (Edge.genuine ν W X) (Edge.genuine ν W Y) u v odd) :
    Tested hν (nested_le U hW) ht s X Y := by
  have hr : Tendsto (fun i => Real.exp (t i) / 2 * s) U atTop :=
    ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two).atTop_mul_const hs
  have hcount : Tendsto (count t s) U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (n : ℝ))] with i hi
    exact (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hi)).mpr hi
  intro x y
  obtain ⟨u, hu⟩ := vector_surjective U hcount (toWhole hν hW ht x)
  obtain ⟨v, hv⟩ := vector_surjective U hcount (toWhole hν hW ht y)
  refine ⟨push ν u, push ν v, ?_, ?_, ?_⟩
  · rw [← embed_vector hν (nested_le U hW), hu, embed_toWhole]
  · rw [← embed_vector hν (nested_le U hW), hv, embed_toWhole]
  intro odd
  unfold Frequency.Vanishes at h ⊢
  filter_upwards [h u v odd] with κ hκ
  refine tendsto_nested ?_ hκ
  filter_upwards [hsep] with i hi
  obtain ⟨B, hX, hY⟩ := hi
  simpa only [push_apply, speed, Edge.genuine_apply] using
    Edge.Heat.whole_limit hν hW hX hY (u.val i) (v.val i) odd
      (Frequency.order κ (Real.exp (t i) / 2)) (Energy.ticks (Real.exp (t i) / 2) s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
