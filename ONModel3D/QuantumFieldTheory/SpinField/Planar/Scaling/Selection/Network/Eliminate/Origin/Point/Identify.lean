module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Bump
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Grid

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Stress.Fixed.Construction.ContactGrid
open Stress.Insertion.Radial (Word)
open scoped Topology

variable {w : Word} {Δ : ℝ} {a : ℕ → Spacing} {U : Ultrafilter ℕ}
    {A : ℕ → (Fin w.length → Site) → ℝ} {u : ℕ → ℝ} {c : ℝ}

private theorem weight_support {k : ℕ} {f : Fin k → RealTest}
    {x : Config 2 k} (hx : x ∈ tsupport (magneticWeight f)) (j : Fin k) :
    x j ∈ tsupport ⇑(f j) := by
  have hs : Function.support (magneticWeight f) ⊆ (fun y => y j) ⁻¹' tsupport ⇑(f j) := by
    intro y hy
    exact subset_tsupport _ (Function.mem_support.mpr
      (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) j (Finset.mem_univ _)))
  exact closure_minimal hs ((isClosed_tsupport _).preimage (continuous_apply j)) hx

private theorem constant {k : ℕ} (b : Spacing) (F : Config 2 k → ℝ) (x : ℝ) :
    gridSum b F (fun _ => x) =
      (∑' y : Fin k → Site, b.val ^ (3*k) * F (position b ∘ y)) * x := by
  rw [gridSum,← tsum_mul_right]
  exact tsum_congr fun y => (mul_assoc ..).symm

def weight (Δ : ℝ) (w : Word) (n : ℕ) : Config 2 w.length → ℝ :=
  magneticWeight (Bump.exterior Δ w n)

def total (Δ : ℝ) (w : Word) (n : ℕ) : ℝ :=
  ∏ j, ∫ y, Bump.exterior Δ w n j y

theorem nonneg (Δ : ℝ) (w : Word) (n : ℕ) (y : Config 2 w.length) :
    0 ≤ weight Δ w n y := by
  unfold weight magneticWeight
  exact Finset.prod_nonneg fun i _ => Bump.exterior_nonneg Δ w n i (y i)

/-- The mesh is sent to zero before shrinking the magnetic windows.
Only a single mesh-independent neighborhood of the limiting word is
required for each precision. -/
theorem identify (ha : Vanishing a) (hu : (U : Filter ℕ) ≤ atTop)
    (hc : Tendsto u (U : Filter ℕ) (𝓝 c))
    (hl : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in atTop, ∀ y : Fin w.length → Site,
      (∀ j, dist (position (a i) (y j)) (w.outer j) ≤ δ) → |A i y - u i| ≤ ε)
    {v : ℕ → ℝ} (hv : ∀ n, Tendsto (fun i => gridSum (a i) (weight Δ w n) (A i))
      (U : Filter ℕ) (𝓝 (v n))) :
    Tendsto v atTop (𝓝 ((w.scale Δ)⁻¹ * c)) := by
  have hm : Tendsto (total Δ w) atTop (𝓝 ((w.scale Δ)⁻¹)) :=
    Bump.product_mass_limit Δ w
  have he (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ‖v n - total Δ w n * c‖ ≤ total Δ w n * ε := by
    obtain ⟨δ,hδ,hd⟩ := hl ε hε
    filter_upwards [Bump.eventually_exterior_support Δ w hδ] with n hn
    let m (i : ℕ) := ∑' y : Fin w.length → Site, (a i).val ^ (3*w.length) *
      weight Δ w n (position (a i) ∘ y)
    have ht : Tendsto m (U : Filter ℕ) (𝓝 (total Δ w n)) :=
      (mass ha (Bump.exterior_compact Δ w n)).mono_left hu
    refine le_of_tendsto_of_tendsto ((hv n).sub (ht.mul hc)).norm (ht.mul_const ε) ?_
    filter_upwards [hd.filter_mono hu] with i hi
    have hw : HasCompactSupport (weight Δ w n) :=
      compact_magneticWeight (Bump.exterior_compact Δ w n)
    have hb := gridSum_error (a i) hw (X := A i) (Y := fun _ => u i) (δ := ε)
      fun y hy => hi y fun j => Metric.mem_closedBall.mp (hn j (weight_support hy j))
    simpa only [constant,Real.norm_of_nonneg (nonneg Δ w n _),m] using hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hscale : 0 < (w.scale Δ)⁻¹ + 1 :=
    add_pos (inv_pos.mpr (w.scale_pos _)) one_pos
  let η := ε/2/((w.scale Δ)⁻¹+1)
  have hη : 0 < η := div_pos (half_pos hε) hscale
  filter_upwards [he η hη,hm.eventually_lt_const (lt_add_one _),
    Metric.tendsto_nhds.mp (hm.mul_const c) _ (half_pos hε)] with n hn hn' hc'
  refine (dist_triangle _ (total Δ w n * c) _).trans_lt ?_
  rw [dist_eq_norm (v n)]
  exact (add_lt_add (hn.trans_lt ((mul_lt_mul_of_pos_right hn' hη).trans_eq
    (mul_div_cancel₀ _ hscale.ne'))) hc').trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Grid
end
