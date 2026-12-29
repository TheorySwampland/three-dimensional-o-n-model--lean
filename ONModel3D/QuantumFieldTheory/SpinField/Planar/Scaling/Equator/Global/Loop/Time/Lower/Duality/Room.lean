module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Room
import Mathlib.Tactic.NormNum

/-! Short physical time motion from sparse finite matrix tests. -/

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
private theorem interpolate_row {i s : ℕ} {h β K : ℝ}
    {X Y : operators Light.Wave.Layer} {B C : Finset Sweep.Site}
    (hx : rowOn W X i B) (hy : Edge.rowOutside W Y i C)
    (hXK : ∀ p, ‖X.val p‖ ≤ K) (hYK : ‖Edge.rowWeak ν W i Y‖ < K)
    (ξ η : sections (family ν))
    (he : ∀ T S, Edge.Fixed hν B K T →
      (∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed hν E K S) →
      Interpolation hν s (⌊Real.exp (t i)/2⌋₊+1) h h (2*h) (β*h)
        T S (ξ.val i) (η.val i)) :
    SparseRow (Crossing.R₀ t i) h β (Crossing.wholeSample hν t W X Y ξ η s i) := by
  let N := ⌊Real.exp (t i)/2⌋₊+1
  have hN : Crossing.R₀ t i = (N : ℝ) := by
    simp only [Crossing.R₀, Crossing.R, Light.Plane.speed, N, Nat.cast_add, Nat.cast_one]
  rw [hN]
  obtain ⟨A, hE, hA⟩ := finite_outside hν hW hy hYK
  obtain ⟨T, S, ht, hs, herr⟩ := truncate hν hW hx hXK hE hA (ξ.val i) (η.val i)
    ⌊h*(N:ℝ)⌋₊ (s*N) (Real.exp_pos (-(2*h)*(N:ℝ)))
  obtain ⟨f, hf, hb, hj⟩ := he T S ht hs
  refine ⟨f, hf, hb, fun j hj₀ hj' => ?_⟩
  rw [Complex.ofReal_natCast, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (displacedSample (step hν) T S (ξ.val i) (η.val i) (s*N) j) _).trans
    (add_le_add (hj j hj₀ hj') (herr j (Nat.le_floor hj')))

/-- Sparse finite-matrix interpolation yields physical real-time commutation
even against an unbounded exterior. -/
theorem timed_exterior (ht : Tendsto t U atTop) (he : SparseEstimate hν) :
    Surface.TimedExterior hν (nested_le U hW) ht := by
  obtain ⟨β,hβ,hc⟩ := commute_of_sparse_rows hν hW ht
  intro a b δ hδ
  obtain ⟨s,h,hs,hh,hh',hf⟩ := he a b (δ/2) (half_pos hδ) β hβ
  refine ⟨h/8,div_pos hh (by norm_num),?_⟩
  intro u hu Q P hQ hP X Y hX hY
  have hR : Light.Plane.InRect (nested U W) t (rectangle a b) Q := ⟨a,b,Subset.rfl,hQ⟩
  refine hc hs hh hh' hu hR.framed hX ?_
  intro ξ η
  obtain ⟨A,hA⟩ := ξ.property
  obtain ⟨D,hD⟩ := η.property
  obtain ⟨K,hK,hL,hXK,hYK⟩ := common_bound ν W X Y (max A D)
  have hr : Tendsto (fun i => Real.exp (t i)/2) U atTop :=
    (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  filter_upwards [separated hW hδ hQ hP hX hY, hr.eventually (hf K hK)] with i hi he'
  obtain ⟨B,C,hx,hy,hB,hC⟩ := hi
  refine interpolate_row hν hW hx hy hXK (hYK i) ξ η ?_
  rintro T S hT ⟨E,hd,hS⟩
  exact he' B E hB (hC E hd) T S hT hS (ξ.val i) (η.val i)
    ((hA i).trans ((le_max_left _ _).trans hL)) ((hD i).trans ((le_max_right _ _).trans hL))

/-- A protected ball inside every nonempty open plane window. -/
theorem room (ht : Tendsto t U atTop) (he : SparseEstimate hν)
    {D : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty) :
    Recovery.Plane.Protect.Room hν hW ht D :=
  Surface.TimedExterior.room hW (timed_exterior hν hW ht he) hd hn

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
