module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Ray

/-! A single additional stress insertion gives a common error at
infinity. Taking the lattice limit on the subspace of charges
retained by the preparation and then using stability in the width
yields the strong comparison on every bounded central test. -/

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
open Stress.Fixed.Gap.Compact (productControl)
open NonGaussian.Threshold (free_at_chi)
variable {u : Ultrafilter ι} {a : κ → ℝ} {q : Fin 3}
    {Y : κ → ι → Wall.Observable} {R M : ℝ} {n : ℕ}

theorem Integrals.rate [l.NeBot] [m.NeBot] (h : Integrals l m N q a Y d R M (n+1))
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hu : d ≤ n) (hc : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0))
    (hw : ∀ᶠ ε in m, 0 < a ε ∧ Window l N (Y ε) (a ε) d C)
    (hr : 32 < R) (hm : 1 ≤ M)
    (hf : ∀ s : ℝ, 0 < s → ∀ A : ι → Observable, Probe l N s A → ∀ t : ℝ, 32 * s < t →
      Tendsto (pairing A (translated q N a d Y) t) (m.curry l)
        (𝓝 (mixed l m A (translated q N a d Y) t))) :
    ∃ B > (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ X : ι → Observable,
      (∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) →
      ∃ (G : ℝ → ℝ) (b : ℝ), Tendsto G atTop (𝓝 b) ∧
        ∀ y : ℝ, R * s < y →
          Tendsto (fun z => y ^ (2*d) * pairing X (translated q N a d Y) y z)
            (m.curry l) (𝓝 (G y)) ∧
          |G y| ≤ B * s ^ d ∧ |G y - b| ≤ B * s ^ (d + 1) * y⁻¹ := by
  have he := remote q hc hn ha hw
  obtain ⟨B,hB,hb⟩ := he.ward ht hd hn
  obtain ⟨D,hD,hd'⟩ := productControl free_at_chi ht
  let U := max 1 (D * max M B)
  have hu' : 1 ≤ U := le_max_left ..
  have hp : 0 < R := by linarith
  have hU : 0 < U ^ (n + 4) := pow_pos (zero_lt_one.trans_le hu') _
  rw [← inv_inv R]
  refine wall_limit (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (by linarith)) hU hu ?_
  rw [inv_inv]
  intro s hs X hx
  have hh (t : ℝ) (hy : R * s ≤ t) :=
    hf s hs X hx t ((mul_lt_mul_of_pos_right hr hs).trans_le hy)
  refine ⟨mixed l m X (translated q N a d Y),fun t hy => hh t hy.le,?_,?_⟩
  · intro y hy
    have hy' : 32 * s < s * y := by
      rw [mul_comm s]
      exact mul_lt_mul_of_pos_right (hr.trans_le hy) hs
    have hf' := mixed_analytic q ht hd hc hn ha hw hs hx hy' (hf s hs X hx)
    exact analyticAt_const.mul (hf'.comp (f := fun t : ℝ => s * t) (analyticAt_const.mul analyticAt_id))
  · intro k hk y hy
    have hy' := hp.trans_le hy
    have hi : Insertion l m N (translated q N a d Y) (position q N) X
        (mixed l m X (translated q N a d Y)) s d M y k := by
      rcases k with _ | k
      · exact he.zero ht hd hn hs (hr.le.trans hy) hm hx (hh _ (by
          rw [mul_comm R]
          exact mul_le_mul_of_nonneg_left hy hs.le))
      · exact h s hs X hx _ (Nat.succ_pos k) hk y hy
    have hm' : 0 < max M B := lt_max_of_lt_right hB
    exact ((hb hs hy' hi).estimate hd' hD hm' hy' hx).trans
      (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (mul_pos hD hm').le (le_max_right 1 (D * max M B)) _).trans
          (pow_le_pow_right₀ hu' (by omega))) (Real.rpow_pos_of_pos hy' _).le)

theorem Integrals.compare [m.NeBot] (h : Integrals ↑u m N q a Y d R M (n+1))
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hu : d ≤ n) (hc : 0 < C)
    (hn : Tendsto N ↑u atTop) (ha : Tendsto a m (𝓝 0))
    (hw : ∀ᶠ ε in m, 0 < a ε ∧ Window ↑u N (Y ε) (a ε) d C)
    (hr : 32 < R) (hm : 1 ≤ M)
    (hs : ∀ s : ℝ, 0 < s → ∀ y : ℝ, 32 * s < y →
      Stable ↑u m N (translated q N a d Y) d s y) :
    Compare ↑u m N (translated q N a d Y) d := by
  have he := remote q hc hn ha hw
  obtain ⟨B,_,hb⟩ := h.rate ht hd hu hc hn ha hw hr hm fun s hs' X hx y hy =>
    he.limit ht hd hn hs' hx hy.le (hs s hs' y hy)
  refine Compare.of_rate hn (he.support ht hd hn)
    (fun s hs' => (eventually_gt_atTop (32*s)).mono (hs s hs')) ?_
  intro s hs'
  refine ⟨B * s ^ (d+1),R*s,fun X hx => ?_⟩
  obtain ⟨G,b,_,hG⟩ := hb s hs' X hx
  exact ⟨G,b,fun y hy => ⟨(hG y hy).1,(hG y hy).2.2⟩⟩

theorem Integrals.compare_width {P : Fiber} {χ : P.Charge} {a B : ℝ}
    {Y : ℕ → ι → Wall.Observable}
    (h : Integrals ↑u atTop N q (width a) Y (P.bottom χ) R M (n+1))
    (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ) (hu : P.bottom χ ≤ n) (hc : 0 < C)
    (hn : Tendsto N ↑u atTop) (ha : 0 < a)
    (hw : ∀ᶠ k in atTop, Window ↑u N (Y k) (width a k) (P.bottom χ) C)
    (hb : ∀ᶠ k in atTop, Matches P χ ↑u N (Y (k+1)) (Y k) (width a k) B)
    (hr : 32 < R) (hm : 1 ≤ M) :
    Compare ↑u atTop N (translated q N (width a) (P.bottom χ) Y) (P.bottom χ) :=
  h.compare ht hd hu hc hn (width_zero a) (hw.mono fun k hk => ⟨width_pos ha k,hk⟩) hr hm
    (fun _ hs _ hy => stable_width q ht hd ha hc hn hw hb hs hy.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
