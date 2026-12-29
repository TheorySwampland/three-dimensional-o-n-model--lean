module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Commute
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip.Estimate

/-! Pass from finite exterior matrices to arbitrary row observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (rectangle samplePoint step Whole)
open Light.Frequency (displaced displacedSample order)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Light
open Light.Plane (rowOn nested nested_le family compact_rectangle)
open Light.Ultra (operators sections)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
/-- A whole-plane exterior observation is a bounded weak limit of finite
matrices away from the entire interior, at fixed lattice spacing. -/
theorem finite_outside {Y : operators Light.Wave.Layer} {i : ℕ}
    {C : Finset Sweep.Site} {K : ℝ} (hy : Edge.rowOutside W Y i C)
    (hK : ‖Edge.rowWeak ν W i Y‖ < K) :
    ∃ S : ℕ → Whole ν →L[ℂ] Whole ν,
      (∀ d, ∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed hν E K (S d)) ∧
      ∀ x y : Whole ν, Tendsto (fun d => inner ℂ x (S d y)) atTop
        (𝓝 (inner ℂ x (Edge.rowWeak ν W i Y y))) :=
  exterior hν _ K (dense hν _ hK) C (Edge.digit_commute_rowWeak hν hW hy)

/-- A finite exterior test for both parities suffices even for the entire
complementary lattice as the second support. -/
theorem exterior_test (ht : Tendsto t U atTop) (h : ExteriorEstimate hν) :
    Surface.ExteriorTest hν (nested_le U hW) ht := by
  intro a b δ hδ Q P hQ hP X Y hX hY
  obtain ⟨K, hK, _, hXK, hYK⟩ := common_bound ν W X Y 0
  obtain ⟨s, hs, he⟩ := h a b (δ/2) K (half_pos hδ) hK
  have hsep : ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B ∧ Edge.rowOutside W Y i B :=
    (Edge.rows_of_rectangle hW hδ hQ hP hX hY).mono fun _ hi => ⟨_, hi⟩
  let r (i : ℕ) := Real.exp (t i) / 2
  have hr : Tendsto r U atTop := (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  have hn : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ i in U, ∀ odd : Bool,
      ‖displaced (step hν) ((Edge.genuine ν W X).val i) ((Edge.genuine ν W Y).val i) odd
        (order κ (r i)) (Energy.ticks (r i) s)‖ ≤ K*K*Real.exp (-(order κ (r i) : ℝ)) := by
    filter_upwards [he] with κ hκ
    filter_upwards [separated hW hδ hQ hP hX hY, hr.eventually hκ] with i hi he'
    obtain ⟨B, C, hx, hy, hB, hC⟩ := hi
    obtain ⟨S, hE, hS⟩ := finite_outside hν hW hy (hYK i)
    intro odd
    rw [Edge.genuine_apply, Edge.genuine_apply]
    apply displaced_bound hν hW hx hXK hE hS
    rintro T S hT ⟨E, hd, hS⟩
    exact he' B E hB (hC E hd) T S hT hS odd
  exact ⟨s, hs, Light.Plane.tested_of_whole hν hW ht hs hsep
    (Light.Plane.vanishes_of_norm_bound hν hr hn)⟩

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
