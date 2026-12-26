module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Coset
public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Result
public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Atom

/-! Identify the invariant test on the periodic ensemble, including null frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

open Affinity (half)
open Cylinder.Periodic (T)
variable {C β : ℝ} {r R M n : ℕ} [NeZero n] {F : Layer N L × Layer N L → ℝ}

theorem average_orient {z : Layer N L × Layer N L} (hz : layerMean z.1 ≠ 0) :
    average F z = ∫ h : H N, F (Mixture.orient (z,h)) ∂haar (H N) := by
  rw [average_adjust F hz]
  rw [coset F z (adjust_spec (normal z.1)) (pick_cancel (normal z.1))]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [Mixture.orient, Facing.pair, Facing.face, Facing.rotation, pairTurn]

theorem invariant (F : Layer N L × Layer N L → ℝ) (n : ℕ) [NeZero n] (j : ℕ) :
    Bias.Invariant (fun σ : T n L → Spin N => average F (Periodic.read j σ)) :=
  fun g σ => average_turn F g (Periodic.read j σ)

theorem first_ne (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hL : Even L.val)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hn : n = M*L.val) :
    ∀ᵐ σ ∂Periodic.law N L β n, layerMean (Periodic.read (half L r) σ).1 ≠ 0 := by
  have hp := Periodic.stationary N L hβ (Affinity.half_pos hL hr)
    (Affinity.half_pos hL hR) (hn.trans (Mixture.half_add hL hM))
  have hd : ∀ᵐ z ∂Facing.independent N L β, layerMean z.1 ≠ 0 :=
    (measurePreserving_fst (μ := Stationary.law N L β) (ν := Stationary.law N L β)
      ).quasiMeasurePreserving.ae (AngularLimit.mean_ne_zero hN L β)
  exact hp.quasiMeasurePreserving.ae ((withDensity_absolutelyContinuous _ _).ae_le hd)

theorem integral_zero_field (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hL : Even L.val)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hn : n = M*L.val)
    (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ C) :
    (∫ σ, average F (Periodic.read (half L r) σ) ∂Periodic.law N L β n) =
      ∫ p, F (Mixture.sample r p) ∂Mixture.prism N L β n := by
  have hg : Measurable fun p : (T n L → Spin N) × H N => F (Mixture.sample r p) :=
    hF.comp ((Mixture.preserving N L β).measurable.comp
      (((Periodic.continuous_read N L n (half L r)).measurable.comp
        measurable_fst).prodMk measurable_snd))
  have hi : Integrable (fun p => F (Mixture.sample r p)) (Mixture.prism N L β n) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun _ => hb _)
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [first_ne hN hβ hL hr hR hM hn] with σ hσ
  exact average_orient hσ

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
