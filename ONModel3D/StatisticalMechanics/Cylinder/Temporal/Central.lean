module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Linear
public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Limit
public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Truncated
public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Variance
import Mathlib.Tactic

/-! The finite-dimensional central limit applies to a fixed, symmetric
time truncation. The discarded part of the real test is bounded by
the complex second moment for the exact complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}
open Shape (mode ensemble spectrum)
open Excess (lower)

variable {a : ℝ}

theorem finite_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hu : δ < 1/32) (c : Full N S) {B : Finset ℤ} (hs : Symmetric B) {v : ℝ}
    (hv : Tendsto (fun L => power β ρ m A δ r M c L B) widths (𝓝 v)) :
    Tendsto (fun L => ∫ σ, Complex.exp (Complex.I * ((packet m A r c B σ).re : ℂ))
      ∂ensemble N L β ρ m M (lower δ L)) widths (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  obtain ⟨C,hC,hg⟩ := grid_bound m A r M c B
  simp only [← grid_linear]
  refine Cone.limit hN hβ hρ hm hu hC (grid m A r M c B) (.of_forall hg) ?_ (hv.congr' ?_)
  · filter_upwards [fits S,contains M B] with L hL hB
    exact grid_mean hL hB _ _ _ _ _ _ _
  filter_upwards [fits S,contains M B] with L hL hB
  exact (grid_square hL hB hs β A δ hρ hm r c).symm

theorem error_bound (h : Fits L S) {B : Finset ℤ} (hB : B ⊆ times L M)
    (β A δ : ℝ) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) (c : Full N S) :
    (∫ σ, ((packet m A r c (times L M) σ).re - (packet m A r c B σ).re)^2
      ∂ensemble N L β ρ m M (lower δ L)) ≤
      power β ρ m A δ r M c L (times L M) - power β ρ m A δ r M c L B := by
  let D := times L M \ B
  have hD : D ⊆ times L M := Finset.sdiff_subset
  have hi : Integrable (fun σ => ‖packet m A r c D σ‖^2) (ensemble N L β ρ m M (lower δ L)) :=
    ((continuous_packet ..).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [power_sub _ _ _ _ _ _ _ _ _ hB,← packet_square h hD β A δ hρ hm r c]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (.of_forall fun σ => ?_)
  dsimp only
  rw [← Complex.sub_re,packet_sub _ _ _ _ hB,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem full_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hA : 0 < A) (hrel : ρ*A = m^2) (hd : 0 < δ) (hu : δ < 1/32) (ha : δ < a/16)
    (hp : Shape.Power N β ρ m M δ a) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M)
    (c : Full N S) :
    Tendsto (fun L => ∫ σ, Complex.exp (Complex.I * ((packet m A r c (times L M) σ).re : ℂ))
      ∂ensemble N L β ρ m M (lower δ L)) widths
      (𝓝 (Complex.exp (-(Characteristic.variance ρ r R c:ℂ)/2))) := by
  obtain ⟨q,hq,ht,hv⟩ := power_limit hρ hm hA hrel hd ha hp hr hR hM c
  let μ (L : ℕ+) := ensemble N L β ρ m M (lower δ L)
  let X (L : ℕ+) (B : Finset ℤ) (σ : Box L M → Spin N) := (packet m A r c B σ).re
  have hc (L B) : Continuous (X L B) := Complex.continuous_re.comp (continuous_packet ..)
  refine Orientation.truncated (Ω := fun L => Box L M → Spin N) μ X (fun L => times L M)
    q _ (fun L B => (hc L B).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun L B => ((hc L B).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ht ?_
    (fun B hB => finite_limit hN hβ hρ hm hu c hB (hq B))
  intro B
  refine ⟨_,?_,hv.sub (hq B)⟩
  filter_upwards [fits S,contains M B] with L hL hB
  exact error_bound hL hB β A δ hρ hm r c

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
