module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
public import Mathlib.Topology.MetricSpace.Thickening
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.FinCases

/-! # Exact lattice support of a compact physical window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter Set UniqueCFT.Entropy
open Equator.Plane (block_disjoint block_mono layer)

/-- The sites in a fixed row whose sample points belong to a compact window. -/
def frame (t : ℕ → ℝ) (i : ℕ) (K : Set ℂ) (hK : IsCompact K) : Finset Sweep.Site := by
  classical
  let c := hK.isBounded.exists_norm_le.choose
  exact (layer ⌈c * Real.exp (t i)⌉₊).filter (fun x => Plane.samplePoint t i x ∈ K)

theorem mem_frame (t : ℕ → ℝ) (i : ℕ) (K : Set ℂ) (hK : IsCompact K) (x : Sweep.Site) :
    x ∈ frame t i K hK ↔ Plane.samplePoint t i x ∈ K := by
  classical
  let c := hK.isBounded.exists_norm_le.choose
  simp only [frame, Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  have hnorm : ‖Plane.samplePoint t i x‖ ≤ c :=
    hK.isBounded.exists_norm_le.choose_spec (Plane.samplePoint t i x) hx
  rw [Plane.samplePoint, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at hnorm
  change x ∈ layer ⌈c * Real.exp (t i)⌉₊
  rw [layer, Fintype.mem_piFinset]
  intro j
  have hcoord : |(x j : ℝ)| ≤ ‖Sweep.embed x‖ := by
    fin_cases j
    · simpa using Complex.abs_re_le_norm (Sweep.embed x)
    · simpa using Complex.abs_im_le_norm (Sweep.embed x)
  have h := abs_le.mp (hcoord.trans (hnorm.trans (Nat.le_ceil _)))
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

def region (t : ℕ → ℝ) (i : ℕ) (a b : ℂ) : Finset Sweep.Site :=
  frame t i (Plane.rectangle a b) (Plane.compact_rectangle a b)

theorem mem_region (t : ℕ → ℝ) (i : ℕ) (a b : ℂ) (x : Sweep.Site) :
    x ∈ region t i a b ↔ Plane.samplePoint t i x ∈ Plane.rectangle a b :=
  mem_frame t i _ _ x

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
  {K K' : Set ℂ} {δ : ℝ} {Q P : Patch} {X Y : Ultra.operators Wave.Layer}

theorem rowOn_of_window (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hK : IsCompact K)
    (hQ : ∀ᶠ p : Index in Plane.nested U W, ∀ x ∈ Q p.1 p.2.1, Plane.samplePoint t p.1 x ∈ K)
    (hX : Wave.On (Plane.nested U W) Q X) :
    ∀ᶠ i in U, Plane.rowOn W X i (frame t i K hK) := by
  let Q' : Patch := fun i _ => frame t i K hK
  have hsub : ∀ᶠ p : Index in Plane.nested U W, Q.bits p ⊆ Q'.bits p :=
    hQ.mono fun p hp => block_mono le_rfl fun x hx => (mem_frame t p.1 K hK x).mpr (hp x hx)
  have hfit : ∀ᶠ p : Index in Plane.nested U W, Q'.bits p ⊆ Patch.total p := by
    apply Plane.eventually_nested.mpr
    refine .of_forall fun i => Eventually.filter_mono hW (eventually_curry_iff.mpr ?_)
    filter_upwards [Equator.Plane.Limit.eventually_layer (frame t i K hK)] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  exact Plane.eventually_nested.mp (hX.mono hsub hfit)

/-- An exterior region at distance at least `δ` stays disjoint from every
compact window inside the open `δ`-thickening. -/
theorem rowOutside_of_window (hK' : IsCompact K') (hnear : K' ⊆ Metric.thickening δ K)
    (hP : ∀ᶠ p : Index in Plane.nested U W, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ K,
      δ ≤ dist (Plane.samplePoint t p.1 y) z)
    (hY : Wave.On (Plane.nested U W) P Y) :
    ∀ᶠ i in U, rowOutside W Y i (frame t i K' hK') := by
  filter_upwards [Plane.eventually_nested.mp hP, Plane.eventually_nested.mp hY] with i hp hy
  filter_upwards [hp, hy] with q hq hread
  obtain ⟨hs, M, hM⟩ := hread
  refine ⟨P.bits (i, q), block_disjoint q.2 ?_, hs, M, hM⟩
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have hxK' := (mem_frame t i K' hK' x).mp hx'
  obtain ⟨z, hz, hdist⟩ := Metric.mem_thickening_iff.mp (hnear hxK')
  exact (not_lt_of_ge (hq x hx z hz)) hdist

theorem rows_of_window (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hK : IsCompact K) (hδ : 0 < δ)
    (hQ : ∀ᶠ p : Index in Plane.nested U W, ∀ x ∈ Q p.1 p.2.1, Plane.samplePoint t p.1 x ∈ K)
    (hP : ∀ᶠ p : Index in Plane.nested U W, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ K,
      δ ≤ dist (Plane.samplePoint t p.1 y) z)
    (hX : Wave.On (Plane.nested U W) Q X) (hY : Wave.On (Plane.nested U W) P Y) :
    ∀ᶠ i in U, Plane.rowOn W X i (frame t i K hK) ∧ rowOutside W Y i (frame t i K hK) :=
  (rowOn_of_window hW hK hQ hX).and
    (rowOutside_of_window hK (Metric.self_subset_thickening hδ K) hP hY)

theorem rows_of_rectangle {a b : ℂ} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hδ : 0 < δ)
    (hQ : ∀ᶠ p : Index in Plane.nested U W, ∀ x ∈ Q p.1 p.2.1,
      Plane.samplePoint t p.1 x ∈ Plane.rectangle a b)
    (hP : ∀ᶠ p : Index in Plane.nested U W, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ Plane.rectangle a b,
      δ ≤ dist (Plane.samplePoint t p.1 y) z)
    (hX : Wave.On (Plane.nested U W) Q X) (hY : Wave.On (Plane.nested U W) P Y) :
    ∀ᶠ i in U, Plane.rowOn W X i (region t i a b) ∧ rowOutside W Y i (region t i a b) :=
  rows_of_window hW (Plane.compact_rectangle a b) hδ hQ hP hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
