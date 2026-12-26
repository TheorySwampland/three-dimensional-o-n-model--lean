module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Sampling.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sampling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Oscillation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! A fixed pair of narrow unit bumps compares the sampled values
along a vanishing sequence of spacings. The field limit at those
spacings alone suffices to identify the resulting kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Collision NonGaussian Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ} {a : ℕ → Spacing} {μ : FieldLaw 2}

private theorem average (h : Regular ν z Δ) (hS : IsRawField S) (hv : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ)
    {x y : Point 2} (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : RealTest), IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      ∀ᶠ j in atTop, dist (grid ν z (a j) x y) (pair μ f g) < ε := by
  obtain ⟨δ,hδ,ho⟩ := h.oscillation x y hxy (half_pos hε)
  refine ⟨δ,hδ,fun f g hf hg => ?_⟩
  have hm : Tendsto (fun j => gridMass (a j) f * gridMass (a j) g) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hf.mass,hg.mass,mul_one] using
      (Critical.tendsto_gridMass hv f).mul (Critical.tendsto_gridMass hv g)
  let A (j : ℕ) := pair (law ν S z (a j)) f g / (gridMass (a j) f * gridMass (a j) g)
  have hA : Tendsto A atTop (𝓝 (pair μ f g)) := by
    simpa only [div_one] using! (tendsto_pair hl f g).div hm one_ne_zero
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hv).eventually ho,
    hv.eventually_le_const hδ, hv.eventually_le_const zero_lt_one, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp hA _ (half_pos hε)] with j hj hsmall hmesh hpos hnear
  have hav : dist (A j) (grid ν z (a j) x y) ≤ ε/2 := by
    unfold A
    rw [pair_grid h.free hS z f g (a j) hmesh,
      ← integral_rounded f hmesh, ← integral_rounded g hmesh]
    refine average_bound (K := fun u => grid ν z (a j) u.1 u.2)
      (integrable_rounded f hmesh) (integrable_rounded g hmesh)
      (fun _ => hf.nonneg _) (fun _ => hg.nonneg _)
      (integrable_pair_grid ν z f g (a j) hmesh) ?_ ?_
    · intro u v hu hv'
      exact hj (cell (a j) u) (cell (a j) v) (cell (a j) x) (cell (a j) y)
        (Metric.mem_closedBall.mp (hf.support hu)) (Metric.mem_closedBall.mp (hg.support hv'))
        ((rounded_dist (a j) x).trans hsmall) ((rounded_dist (a j) y).trans hsmall)
    · rwa [integral_rounded f hmesh, integral_rounded g hmesh]
  exact (dist_triangle _ (A j) _).trans_lt
    ((add_lt_add_of_le_of_lt ((dist_comm _ _).trans_le hav) hnear).trans_eq (add_halves ε))

theorem sample (h : Regular ν z Δ) (hS : IsRawField S) (hv : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ) :
    ∃ K : Shape, Sampled ν z a K ∧ PairLimit μ K := by
  let K (x y : Point 2) := limUnder atTop (fun j => grid ν z (a j) x y)
  have ht : Sampled ν z a K := by
    intro x y hxy
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hb⟩ := average h hS hv hl hxy (half_pos hε)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hb _ _ (isUnitBumpAt_unitBumpTest x δ hδ) (isUnitBumpAt_unitBumpTest y δ hδ))
    refine ⟨N,fun m hm n hn => ?_⟩
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
  refine ⟨K,ht,?_⟩
  intro x y hxy f g r hr hf hg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := average h hS hv hl hxy (half_pos hε)
  filter_upwards [hr.eventually_le_const hδ] with j hj
  rw [dist_comm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact le_of_tendsto ((ht x y hxy).dist tendsto_const_nhds)
    ((hb _ _ ((hf j).mono hj) ((hg j).mono hj)).mono fun _ he => he.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
