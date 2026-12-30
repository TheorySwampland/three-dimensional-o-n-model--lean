module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full.Row.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row.Omit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row.Omit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate a diagonal omitting a region by an exterior reading.
Fix the accuracy before sending the row index to infinity. Allocate
half the squared error to the forecast and half to the conditional
reading on that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Loop.Time
open Light (Index Patch mesh)
open Equator.Plane (data word)
open Planar.Recovery.Plane.Hole (Reading)


open Light.Wave (rest)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Full (finite_error inner_lattice close)
open Collar (predicted waves)

section

variable (β : ℕ → Band) {W : Ultrafilter (ℕ × ℕ)}
    (a : ℕ → Spacing) {D : Set ℂ} (i : ℕ) (f : Law.FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1)
    (ho : ∀ᶠ q : ℕ × ℕ in W, ∀ x y : Law.Words (i,q),
      rest (Law.bits a D (i,q)) x = rest (Law.bits a D (i,q)) y → f (i,q) x = f (i,q) y)

include ho hf in
theorem omit_error (b c : Reading) {s t δ : ℝ}
    (hr : ∀ᶠ q : ℕ × ℕ in W,
      (∑ w : Law.Words (i,q), Law.mass β (i,q) w *
        (predicted β a D (waves b) (i,q) w - c.wave (i,q) w)^2) ≤ δ^2)
    (hs : Tendsto (fun q : ℕ × ℕ => ∑ w : Law.Words (i, q),
      Law.mass β (i, q) w * (b.wave (i, q) w * f (i, q) w)) W (𝓝 s))
    (ht : Tendsto (fun q : ℕ × ℕ => ∑ w : Law.Words (i, q),
      Law.mass β (i, q) w * (c.wave (i, q) w * f (i, q) w)) W (𝓝 t)) :
    (s - t)^2 ≤ δ^2 := by
  refine le_of_tendsto ((hs.sub ht).pow 2) ?_
  filter_upwards [ho,hr] with q hq he
  exact (finite_error (data (sample (β i) q.1)) (Law.bits_le a D (i, q))
    (b.wave (i, q)) (c.wave (i, q)) (f (i, q)) (hf (i, q)) hq).trans he

private theorem limit_norm : ‖limit β W i f hf‖ ≤ 1 := by
  have h := Edge.rowWeak_norm (β i) W i (Law.seq f hf) (K := 1)
    (.of_forall fun q => Law.norm_row f hf (i, q))
  exact ((Edge.rowWeak (β i) W i (Law.seq f hf)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (UniqueCFT.Entropy.Planar.norm_vacuum _ _).le)

end

variable {β : ℕ → Band} {W : Ultrafilter (ℕ × ℕ)}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2} {D : Set ℂ}

theorem approximate_outside (h : Reheat.Realization S β a z μ) (hs : Opening.Buffer.Screens)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (∀ᶠ q : ℕ × ℕ in W, ∀ x y : Law.Words (i,q),
      rest (Law.bits a D (i,q)) x = rest (Law.bits a D (i,q)) y → f (i,q) x = f (i,q) y) →
    ∃ c : Reading, (∀ k ∈ c.s, planePosition (a i) k.1 ∉ D) ∧
      ‖c.lattice (XY.freeState (β i)) - limit β W i f hf‖ < ε := by
  let δ := ε^2 / 5
  have hδ : 0 < δ := by positivity
  have hδ₂ := half_pos (sq_pos_of_pos hδ)
  filter_upwards [Collar.row_upper h hs hD hδ₂] with i hu ho
  let g := limit β W i f hf
  obtain ⟨b, hb⟩ := approximate β hW i f hf hδ
  obtain ⟨c, hc, hce⟩ := Planar.Recovery.Plane.Arm.Predict.conditional_reading (XY.freeState (β i))
    (Scaling.Equator.Contact.Outer.Multiply.Magnetic.measurable_value b)
    (fun σ => b.le_one _) (a i) D hδ₂
  refine ⟨c, hc, ?_⟩
  have herr : ∀ᶠ q : ℕ × ℕ in W,
      (∑ w : Law.Words (i,q), Law.mass β (i,q) w *
        (predicted β a D (waves b) (i,q) w - c.wave (i,q) w)^2) ≤ δ^2 := by
    filter_upwards [(hu b c hc).filter_mono hW] with q hq
    exact hq.trans ((add_le_add hce.le (le_refl _)).trans_eq (add_halves _))
  have hre (d : Reading) : Tendsto (fun q : ℕ × ℕ => ∑ w : Law.Words (i, q),
      Law.mass β (i, q) w * (d.wave (i, q) w * f (i, q) w)) W (𝓝 (inner ℂ (d.lattice (XY.freeState (β i))) g).re) :=
    ((Complex.continuous_re.tendsto _).comp (pair β i f hf hW d)).congr fun q => Complex.ofReal_re _
  have h₁ : |(inner ℂ (b.lattice (XY.freeState (β i))) g).re - (inner ℂ (c.lattice (XY.freeState (β i))) g).re| ≤ δ :=
    abs_le_of_sq_le_sq ((omit_error β a i f hf ho b c herr (hre b) (hre c))) hδ.le
  have h₂ : |(∫ σ, b.value σ * c.value σ ∂(XY.freeState (β i)).toMeasure) - ∫ σ, c.value σ * c.value σ ∂(XY.freeState (β i)).toMeasure| ≤ δ := by
    refine abs_le_of_sq_le_sq ((omit_error β a i (waves c) (fun p => c.abs_wave_le_one p)
      (.of_forall fun q x y hxy => ?_) b c herr
      ((Predict.table_mul_limit β i b c).mono_left hW)
      ((Predict.table_mul_limit β i c c).mono_left hW))) hδ.le
    obtain ⟨u, _, hu⟩ := Collar.wave_outside a D c (i, q) hc
    change c.wave (i, q) x = c.wave (i, q) y
    rw [hu, hu, hxy]
  have h₂' : |(inner ℂ (b.lattice (XY.freeState (β i))) (c.lattice (XY.freeState (β i)))).re - (inner ℂ (c.lattice (XY.freeState (β i))) (c.lattice (XY.freeState (β i)))).re| ≤ δ := by
    rwa [inner_lattice, inner_lattice, Complex.ofReal_re, Complex.ofReal_re]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((close hδ.le hb.le (c.norm_lattice_le_one (XY.freeState (β i)))
    (limit_norm β i f hf) h₁ h₂').trans_lt ?_)
  have he : 5 * δ = ε^2 := mul_div_cancel₀ _ (by norm_num)
  linarith only [he, hδ]

/-- Choose one reading per row. The achieved accuracy tends to zero
along the mesh filter and the readings avoid the prescribed region
on a set in that filter. -/
theorem select_outside (h : Reheat.Realization S β a z μ) (hs : Opening.Buffer.Screens)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside (Light.Plane.nested U W) a D f) :
    ∃ c : ℕ → Reading, (∀ᶠ i in U, ∀ k ∈ (c i).s, planePosition (a i) k.1 ∉ D) ∧
      Tendsto (fun i => ‖(c i).lattice (XY.freeState (β i)) - limit β W i f hf‖) U (𝓝 0) := by
  classical
  let Good (i n : ℕ) := ∃ c : Reading, 0 < n →
    (∀ k ∈ c.s, planePosition (a i) k.1 ∉ D) ∧
      ‖c.lattice (XY.freeState (β i)) - limit β W i f hf‖ < 1 / ((n:ℝ)+1)
  have hg (n : ℕ) : ∀ᶠ i in U, Good i n := by
    have he : 0 < 1 / ((n:ℝ)+1) := by positivity
    filter_upwards [Light.Plane.eventually_nested.mp ho,
      (approximate_outside h hs hW hD f hf he).filter_mono hu] with i hi he'
    obtain ⟨c,hc⟩ := he' hi
    exact ⟨c,fun _ => hc⟩
  let m (i : ℕ) := Nat.findGreatest (Good i) i
  have hm : Tendsto m U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu,hg n] with i hi hx
    exact Nat.le_findGreatest (P := Good i) hi hx
  have h₀ (i : ℕ) : Good i 0 := by
    obtain ⟨b,_⟩ := approximate β hW i f hf one_pos
    exact ⟨b,fun h => (Nat.lt_irrefl _ h).elim⟩
  have h₁ (i : ℕ) : Good i (m i) := Nat.findGreatest_spec (Nat.zero_le _) (h₀ i)
  choose c hc using h₁
  refine ⟨c,(hm.eventually_gt_atTop 0).mono fun i hi => (hc i hi).1,?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((hm.eventually_gt_atTop 0).mono fun i hi => (hc i hi).2.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full
end
