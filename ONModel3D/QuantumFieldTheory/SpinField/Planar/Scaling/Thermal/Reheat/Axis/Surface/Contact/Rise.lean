module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sweep
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Take the two limits in order, first the row and then the
aperture. A compulsory increase on a unit interval survives both
limits. Bounded monotonicity rules it out sufficiently far along any
one orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Set MeasureTheory
open scoped Topology

def Rise (M : ℕ → ℕ → ℝ → ℝ) (U : Ultrafilter ℕ) (a b y : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, ∀ᶠ i in U, y ≤ M i k b - M i k a + e k

variable {M : ℕ → ℕ → ℝ → ℝ} {B : ℝ} {U : Ultrafilter ℕ}

private theorem bounded_limit {f : ℕ → ℝ} (h : ∀ᶠ i in U, |f i| ≤ B) :
    Tendsto f U (𝓝 (limUnder U f)) ∧ |limUnder U f| ≤ B := by
  have hm : ∀ᶠ i in U, f i ∈ Icc (-B) B := h.mono fun _ hi => abs_le.mp hi
  obtain ⟨q,_,hq⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hm
  have ht : Tendsto f U (𝓝 (limUnder U f)) := tendsto_nhds_limUnder ⟨q,hq⟩
  exact ⟨ht,le_of_tendsto ht.abs h⟩

theorem limit_of_rise (U : Ultrafilter ℕ)
    (hb : ∀ᶠ k in atTop, ∀ s : ℝ, ∀ᶠ i in U, |M i k s| ≤ B) :
    ∃ m : ℝ → ℝ, (∀ s, |m s| ≤ B) ∧ ∀ a b y, Rise M U a b y → y ≤ m b - m a := by
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let p (s : ℝ) (k : ℕ) := limUnder U (fun i => M i k s)
  let m (s : ℝ) := limUnder V (p s)
  have hl (s : ℝ) : Tendsto (p s) V (𝓝 (m s)) ∧ |m s| ≤ B := by
    apply bounded_limit
    filter_upwards [hb.filter_mono hV] with k hk
    exact (bounded_limit (hk s)).2
  refine ⟨m,fun s => (hl s).2,?_⟩
  rintro a b y ⟨e,he,h⟩
  have ht := ((hl b).1.sub (hl a).1).add (he.mono_left hV)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hb.filter_mono hV,h.filter_mono hV] with k hk hk'
  exact ge_of_tendsto (((bounded_limit (hk b)).1.sub (bounded_limit (hk a)).1).add_const (e k)) hk'

theorem quiet_orbit {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hb : ∀ᶠ k in atTop, ∀ r : ℝ, ∀ᶠ i in U, |M i k r| ≤ B)
    (hm : ∀ a b : ℝ, a ≤ b → Rise M U a b 0)
    {Q : ℝ → ℕ → Prop} {ε : ℝ} (he : 0 < ε)
    (h : ∀ r : ℝ, (∀ᶠ i in U, ¬Q r i) → Rise M U r (r+1) ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in U, Q (s j) i := by
  obtain ⟨m,hB,hh⟩ := limit_of_rise U hb
  have ho : Monotone m := fun a b hab => sub_nonneg.mp (hh _ _ _ (hm a b hab))
  have hu : BddAbove (range m) := ⟨B,by
    rintro _ ⟨x,rfl⟩
    exact (le_abs_self _).trans (hB x)⟩
  have ht := tendsto_atTop_ciSup ho hu
  have ht' := (ht.comp (tendsto_atTop_add_const_right atTop 1 hs)).sub (ht.comp hs)
  rw [sub_self] at ht'
  filter_upwards [ht'.eventually_lt_const he] with j hj
  by_contra hn
  exact hj.not_ge (hh _ _ _ (h (s j) (not_eventually.mp hn).eventually))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
