module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Width

/-! The lattice limits and real analyticity needed for radial
inversion follow from the positive preparations. The remaining
input is the positive-order stress integral for the given mixed
pairings. The point width may run through an ultrafilter or through
all successive halvings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Selection.Threshold (Fiber)
open Detection.Positive (Window)
variable {u : Ultrafilter ι} {v : Ultrafilter κ} {a : κ → ℝ} {q : Fin 3}
    {Y : κ → ι → Wall.Observable} {R M : ℝ} {n : ℕ}

/-- On the physical scale of the probe, the signed stress integrals
only concern strictly positive derivative orders. -/
def Integrals (l : Filter ι) (m : Filter κ) (N : ι → ℕ) (q : Fin 3)
    (a : κ → ℝ) (Y : κ → ι → Wall.Observable) (d R M : ℝ) (n : ℕ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ A : ι → Observable, Probe l N s A →
    ∀ k : ℕ, 0 < k → k ≤ n + 1 → ∀ y : ℝ, R ≤ y →
      Insertion l m N (translated q N a d Y) (position q N) A
        (mixed l m A (translated q N a d Y)) s d M y k

theorem Integrals.decay [l.NeBot] [m.NeBot] (h : Integrals l m N q a Y d R M n)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hu : d ≤ n) (hc : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0))
    (hw : ∀ᶠ ε in m, 0 < a ε ∧ Window l N (Y ε) (a ε) d C)
    (hr : 32 < R) (hm : 1 ≤ M)
    (hf : ∀ s : ℝ, 0 < s → ∀ A : ι → Observable, Probe l N s A → ∀ t : ℝ, 32 * s < t →
      Tendsto (pairing A (translated q N a d Y) t) (m.curry l)
        (𝓝 (mixed l m A (translated q N a d Y) t))) :
    ∃ D > (0 : ℝ), Decay l m N (translated q N a d Y) d D R := by
  have he := remote q hc hn ha hw
  have hp : 0 < R := by linarith
  rw [← inv_inv R]
  refine he.decay ht hd hn (inv_pos.mpr hp) (by rw [inv_inv]; exact hr.le) hm hu ?_
  rw [inv_inv]
  intro s hs A hA
  refine ⟨mixed l m A (translated q N a d Y),
    fun t ht' => hf s hs A hA t ((mul_lt_mul_of_pos_right hr hs).trans_le ht'),?_,h s hs A hA⟩
  intro y hy
  have hy' : 32 * s < s * y := by
    rw [mul_comm s]
    exact mul_lt_mul_of_pos_right (hr.trans_le hy) hs
  have hh := mixed_analytic q ht hd hc hn ha hw hs hA hy' (hf s hs A hA)
  exact analyticAt_const.mul (hh.comp (f := fun t : ℝ => s * t) (analyticAt_const.mul analyticAt_id))

theorem Integrals.ultra (h : Integrals ↑u ↑v N q a Y d R M n)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hu : d ≤ n) (hc : 0 < C)
    (hn : Tendsto N ↑u atTop) (ha : Tendsto a ↑v (𝓝 0))
    (hw : ∀ᶠ ε in (v : Filter κ), 0 < a ε ∧ Window ↑u N (Y ε) (a ε) d C)
    (hr : 32 < R) (hm : 1 ≤ M) :
    ∃ D > (0 : ℝ), Decay ↑u ↑v N (translated q N a d Y) d D R := by
  have he := remote q hc hn ha hw
  exact h.decay ht hd hu hc hn ha hw hr hm
    (fun _ hs _ hA _ hy => he.ultralimit ht hd hn hs hA hy.le)

theorem Integrals.dyadic {P : Fiber} {χ : P.Charge} {a B : ℝ}
    {Y : ℕ → ι → Wall.Observable} (h : Integrals ↑u atTop N q (width a) Y (P.bottom χ) R M n)
    (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ) (hu : P.bottom χ ≤ n) (hc : 0 < C)
    (hn : Tendsto N ↑u atTop) (ha : 0 < a)
    (hw : ∀ᶠ k in atTop, Window ↑u N (Y k) (width a k) (P.bottom χ) C)
    (hb : ∀ᶠ k in atTop, Matches P χ ↑u N (Y (k+1)) (Y k) (width a k) B)
    (hr : 32 < R) (hm : 1 ≤ M) :
    ∃ D > (0 : ℝ), Decay ↑u atTop N (translated q N (width a) (P.bottom χ) Y)
      (P.bottom χ) D R := by
  have hw' : ∀ᶠ k in atTop, 0 < width a k ∧ Window ↑u N (Y k) (width a k) (P.bottom χ) C :=
    hw.mono fun k hk => ⟨width_pos ha k,hk⟩
  have he := remote q hc hn (width_zero a) hw'
  refine h.decay ht hd hu hc hn (width_zero a) hw' hr hm ?_
  intro s hs A hA y hy
  exact he.limit ht hd hn hs hA hy.le (stable_width q ht hd ha hc hn hw hb hs hy.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
