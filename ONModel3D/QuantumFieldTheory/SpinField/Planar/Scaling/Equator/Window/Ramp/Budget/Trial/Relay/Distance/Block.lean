module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Ambient
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Move an averaged local estimate from its own exterior to a larger
one by conditioning. The change of ambient volume is confined to
the small exterior layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}

variable {n r d p : ℕ} {o : Site} {A M : ℝ}

/-- Spatial average with a common, larger exterior. -/
def block (i : Distance) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) (D : Finset Site) (o : Site) (n : ℕ) (σ : SpinConfiguration 2) :=
  (∑ x ∈ move o (box n), i.score betaChi ν D (move x (box r)) σ) / (move o (box n)).card

theorem continuous_block (i : Distance) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) (D : Finset Site) (o : Site) (n : ℕ) :
    Continuous (i.block ν r D o n) :=
  (continuous_finsetSum _ fun _ _ => i.continuous_score _ _ _ _).div_const _

theorem block_nonneg (i : Distance) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) (D : Finset Site) (o : Site) (n : ℕ) (σ : SpinConfiguration 2) :
    0 ≤ i.block ν r D o n σ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => i.score_nonneg _ _ _ _ _) (Nat.cast_nonneg _)

theorem block_boundary (i : Distance) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hn : 2 * r ≤ n) (o : Site) :
    DependsOn (i.block ν r (move o (box (2 * n))) o n) (move o (box (2 * n + 1)) : Set Site) := by
  intro σ τ he
  rw [block, block]
  apply congrArg (· / ((move o (box n)).card : ℝ))
  apply Finset.sum_congr rfl
  intro x hx
  exact i.score_boundary betaChi ν (inner hn hx)
    (fun j hj => he j (Prediction.surround o (2 * n) (Finset.mem_sdiff.mp hj).1))

theorem block_le (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (r : ℕ) (ho : move o (box (2 * n)) ⊆ D) (σ : SpinConfiguration 2) :
    i.block ν r D o n σ ≤ ∫ τ, i.block ν r (move o (box (2 * n))) o n τ
      ∂(updateLaw betaChi D σ).toMeasure := by
  simp only [block, integral_div]
  rw [integral_finsetSum _ fun x _ => (i.continuous_score _ _ _ _).integrable_of_hasCompactSupport
    (.of_compactSpace _)]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    i.score_compare (Invariant.full hν _) ho σ) (Nat.cast_nonneg _)

theorem updated_power {f g : SpinConfiguration 2 → ℝ}
    (hu : Updates β D μ) (hp : Even p)
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ σ, 0 ≤ f σ)
    (he : ∀ σ, f σ ≤ ∫ τ, g τ ∂(updateLaw β D σ).toMeasure) :
    (∫ σ, f σ ^ p ∂μ.toMeasure) ≤ ∫ σ, g σ ^ p ∂μ.toMeasure := by
  have hi : Integrable (fun σ => g σ ^ p) μ.toMeasure :=
    (hg.pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hu.integral hi]
  refine integral_mono ((hf.pow p).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hu.integrable hi) (fun σ => (pow_le_pow_left₀ (hn σ) (he σ) p).trans ?_)
  exact (hp.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow p).continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hg.pow p).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem block_power (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (hn : 2 * r ≤ n) (hn' : 1 ≤ n) (hd : 2 * n ≤ d) (hp : Even p) (hp' : p ≠ 0)
    (hm : 1 ≤ M)
    (hδ : Collar.Dominates (Collar.localLaw o d) (Collar.localLaw o n)
      (move o (box (32 * n))) M)
    (he : (∫ σ, Spatial.average (i.field ν r) n o σ ^ p
      ∂(Spatial.reference n o).toMeasure) ≤ A ^ p) :
    (∫ σ, i.block ν r (move o (box d)) o n σ ^ p
      ∂(Collar.localLaw o d).toMeasure) ≤ (M * A) ^ p := by
  have ha := FreeReference.local_box hν o (show 1 ≤ d by omega)
  have hi := ha.inside (move o (box d)) le_rfl
  have ht := i.block_boundary ν hn o
  have hs := cube_inside o (show 2 * n + 1 ≤ 32 * n by omega)
  exact (updated_power hi hp (i.continuous_block _ _ _ _ _) (i.continuous_block _ _ _ _ _)
    (i.block_nonneg _ _ _ _ _) (i.block_le hν r (cube_inside o hd))).trans
      (hδ.power hm hp hp' (i.continuous_block _ _ _ _ _)
        (ht.mono (Finset.coe_subset.mpr hs)) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
