module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Room

/-! Commute interior readings for a short time with arbitrary
exterior readings along a vanishing mass sequence. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Set
open Ultra (sections operators)
open Light.Plane (rowOn nested nested_le rectangle samplePoint)
open Lower.Duality (SparseRow separated)
open Light.Frequency (displacedSample)

section

variable (χ : ℕ → Band)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

/-- The time interval for commuting with exterior readings depends only on the
rectangle and its separation from the exterior. -/
def TimedExterior : Prop :=
  ∀ a b : ℂ, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ u : ℝ, |u| < c → ∀ {Q P : Patch},
      (∀ᶠ p : Index in V, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b) →
      (∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
        δ ≤ dist (samplePoint t p.1 y) z) →
      ∀ X Y, Light.Wave.On V Q X → Light.Wave.On V P Y →
        Commute (time χ hV ht (u : ℂ) * observe χ hV ht X * time χ hV ht (-(u : ℂ)))
          (observe χ hV ht Y)

end

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (χ : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
private theorem interpolate_row {i s : ℕ} {h β K : ℝ}
    {X Y : operators Light.Wave.Layer} {B C : Finset Sweep.Site}
    (hx : rowOn W X i B) (hy : Light.Edge.rowOutside W Y i C)
    (hXK : ∀ p, ‖X.val p‖ ≤ K) (hYK : ‖Edge.rowWeak (χ i) W i Y‖ < K)
    (ξ η : sections (family χ))
    (he : ∀ T S, Edge.Fixed (χ i) B K T →
      (∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed (χ i) E K S) →
      Interpolation (χ i) s (⌊Real.exp (t i)/2⌋₊+1) h h (2*h) (β*h)
        T S (ξ.val i) (η.val i)) :
    SparseRow (Lower.Crossing.R₀ t i) h β (Speed.Crossing.wholeSample χ t W X Y ξ η s i) := by
  let N := ⌊Real.exp (t i)/2⌋₊+1
  have hN : Lower.Crossing.R₀ t i = (N : ℝ) := by
    simp only [Lower.Crossing.R₀, Lower.Crossing.R, Light.Plane.speed, N, Nat.cast_add, Nat.cast_one]
  rw [hN]
  obtain ⟨A, hE, hA⟩ := finite_outside (χ i) hW hy hYK
  obtain ⟨T, S, ht, hs, herr⟩ := truncate (χ i) hW hx hXK hE hA (ξ.val i) (η.val i)
    ⌊h*(N:ℝ)⌋₊ (s*N) (Real.exp_pos (-(2*h)*(N:ℝ)))
  obtain ⟨f, hf, hb, hj⟩ := he T S ht hs
  refine ⟨f, hf, hb, fun j hj₀ hj' => ?_⟩
  rw [Complex.ofReal_natCast, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (displacedSample (step (χ i)) T S (ξ.val i) (η.val i) (s*N) j) _).trans
    (add_le_add (hj j hj₀ hj') (herr j (Nat.le_floor hj')))

/-- Sparse finite-matrix interpolation yields physical real-time commutation
even against an unbounded exterior. -/
theorem timed_exterior (ht : Tendsto t U atTop)
    (hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (χ i)) U (𝓝 0)) (he : SparseEstimate) :
    TimedExterior χ (nested_le U hW) ht := by
  obtain ⟨β,hβ,hc⟩ := commute_of_sparse_rows χ hW ht
  intro a b δ hδ
  obtain ⟨s,h,hs,hh,hh',hf⟩ := he a b (δ/2) (half_pos hδ) β hβ
  refine ⟨h/8,div_pos hh (by norm_num),?_⟩
  intro u hu Q P hQ hP X Y hX hY
  have hR : Light.Plane.InRect (nested U W) t (rectangle a b) Q := ⟨a,b,Subset.rfl,hQ⟩
  refine hc hs hh hh' hu hR.framed hX ?_
  intro ξ η
  obtain ⟨A,hA⟩ := ξ.property
  obtain ⟨D,hD⟩ := η.property
  obtain ⟨K,hK,hL,hXK,hYK⟩ := common_bound χ W X Y (max A D)
  have hr : Tendsto (fun i => Real.exp (t i)/2) U atTop :=
    (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  have hm' : Tendsto (fun i => Real.exp (t i)/2 * Thermal.m (χ i)) U (𝓝 0) := by
    simpa only [div_mul_eq_mul_div, zero_div] using hm.div_const 2
  obtain ⟨d,hd,hf'⟩ := hf K hK
  filter_upwards [separated hW hδ hQ hP hX hY, hr.eventually hf',
    hm'.eventually_lt_const hd] with i hi he' hmass
  obtain ⟨B,C,hx,hy,hB,hC⟩ := hi
  refine interpolate_row χ hW hx hy hXK (hYK i) ξ η ?_
  rintro T S hT ⟨E,hd,hS⟩
  exact he' (χ i) hmass B E hB (hC E hd) T S hT hS (ξ.val i) (η.val i)
    ((hA i).trans ((le_max_left _ _).trans hL)) ((hD i).trans ((le_max_right _ _).trans hL))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
