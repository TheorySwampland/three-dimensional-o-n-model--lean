module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Belt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Comparison of the free angular law of a finite subgraph with the
annular state. Internal couplings may already have been weakened in
both graphs, and no connectedness of the retained volume is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram FixedCenter.Four
open Exclusion Endpoint
open XY.Current (internalBonds internal_mono)
open scoped ComplexConjugate

variable {Λ Ω : Finset Site} {K R n : ℕ} {b t : ℝ}

/-- Keep the labels of the larger graph and set all edges outside the
induced graph to zero. -/
def retain (Λ Ω : Finset Site) (K R : ℕ) (hb : 0 ≤ b) :
    Bridge.Graph ↥Ω ↥(internalBonds Ω) where
  left := (graph Ω K R hb).left
  right := (graph Ω K R hb).right
  coupling e := if e.val ∈ internalBonds Λ then coupling K R b e.val else 0
  nonneg e := ite_nonneg ((graph Ω K R hb).nonneg e) le_rfl

theorem retain_le (Λ Ω : Finset Site) (K R : ℕ) (hb : 0 ≤ b) :
    (retain Λ Ω K R hb).coupling ≤ (graph Ω K R hb).coupling := by
  intro e
  change (if e.val ∈ internalBonds Λ then (graph Ω K R hb).coupling e else 0) ≤ _
  split
  · exact le_rfl
  · exact (graph Ω K R hb).nonneg e

theorem retain_score (h : Λ ⊆ Ω) (K R : ℕ) (hb : 0 ≤ b) (x : ↥Ω → Circle) :
    Word.score (graph Λ K R hb).charge (graph Λ K R hb).coupling 1
      (Finset.restrict₂ (π := fun _ => Circle) h x) =
    Word.score (retain Λ Ω K R hb).charge (retain Λ Ω K R hb).coupling 1 x := by
  let ι := Patch.inclusion (internal_mono h)
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
  · intro e he
    have h0 : e.val ∉ internalBonds Λ := fun he' => he ⟨⟨e.val, he'⟩, rfl⟩
    simp only [retain, ite_eq_right h0, zero_mul]
  · intro e
    have h1 : (ι e).val ∈ internalBonds Λ := e.property
    simp only [retain, ite_eq_left h1]
    rfl

theorem retain_map (h : Λ ⊆ Ω) (K R : ℕ) (hb : 0 ≤ b) :
    (angles (retain Λ Ω K R hb)).toMeasure.map
        (Finset.restrict₂ (π := fun _ => Circle) h) = (angles (graph Λ K R hb)).toMeasure := by
  let π := Finset.restrict₂ (π := fun _ => Circle) h
  let F := Word.score (graph Λ K R hb).charge (graph Λ K R hb).coupling 1
  have hπ : Measurable π := Finset.measurable_restrict₂ (X := fun _ => Circle) h
  have hf : Continuous F := Word.continuous_score _ _ _
  have hvol : XY.product ↥Λ = (XY.product ↥Ω).map π :=
    isProjectiveMeasureFamily_pi (fun _ : Site => XY.uniform) Ω Λ h
  change ((XY.product ↥Ω).tilted (Word.score _ _ _)).map π = (XY.product ↥Λ).tilted F
  rw [hvol, show Word.score (retain Λ Ω K R hb).charge (retain Λ Ω K R hb).coupling 1 =
    F ∘ π from funext fun x => (retain_score h K R hb x).symm]
  ext s hs
  rw [Measure.map_apply hπ hs, tilted_apply_eq_ofReal_integral' _ (hπ hs),
    tilted_apply_eq_ofReal_integral' _ hs, integral_map hπ.aemeasurable hf.rexp.aestronglyMeasurable,
    setIntegral_map hs (hf.rexp.div_const _).aestronglyMeasurable hπ.aemeasurable]
  rfl

private theorem magnetic_restrict (h : Λ ⊆ Ω) (hs : sites t n ⊆ Λ) (x : ↥Ω → Circle) :
    magnetic t n (spin Λ (Finset.restrict₂ (π := fun _ => Circle) h x)) =
      magnetic t n (spin Ω x) := by
  apply magnetic_eq_of_eqOn
  intro y hy
  rw [spin, spin, fillRegion, fillRegion, dite_eq_left (hs hy), dite_eq_left (h (hs hy))]
  rfl

theorem retain_pair (h : Λ ⊆ Ω) (K R : ℕ) (hb : 0 ≤ b)
    (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) :
    pairing (spin Λ) (angles (graph Λ K R hb)) t n =
      pairing (spin Ω) (angles (retain Λ Ω K R hb)) t n := by
  have hc : Continuous fun z => magnetic t n (spin Λ z) ^ 4 * conj (magnetic 1 n (spin Λ z) ^ 4) :=
    (((continuous_magnetic _ _).comp (continuous_spin _)).pow 4).mul
      (Complex.continuous_conj.comp (((continuous_magnetic _ _).comp (continuous_spin _)).pow 4))
  rw [pairing, pairing, ← retain_map h K R hb, integral_map
    (Finset.measurable_restrict₂ (X := fun _ => Circle) h).aemeasurable hc.aestronglyMeasurable]
  simp only [magnetic_restrict h hi, magnetic_restrict h ho]

theorem pairing_subset (h : Λ ⊆ Ω) (K R : ℕ) (hb : 0 ≤ b)
    (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) (ht : 0 < t) (hn : 0 < n) :
    pairing (spin Λ) (angles (graph Λ K R hb)) t n ≤
      pairing (spin Ω) (angles (graph Ω K R hb)) t n := by
  rw [retain_pair h K R hb hi ho]
  exact Endpoint.pairing_mono _ _ rfl (retain_le Λ Ω K R hb)
    (hi.trans h) (ho.trans h) ht hn

theorem pairing_subgraph (K R : ℕ) (hb : 0 ≤ b)
    (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) (ht : 0 < t) (hn : 0 < n) :
    pairing (spin Λ) (angles (graph Λ K R hb)) t n ≤ pairing id (state K R b) t n := by
  refine ge_of_tendsto (tendsto_pairing K R hb t n) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω h
  exact pairing_subset h K R hb hi ho ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
