module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Transfer
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Extract one increasing subsequence for the pole and all the
finite-mesh readings together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ} {T : ℝ} {n : ℕ}
    {t : ℕ → ℝ} {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ}

theorem Transfer.select {U : Filter ℕ} [U.NeBot] (hu : U ≤ atTop)
    (hpole : Integrable J ρ.toMeasure)
    (hcharge : ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → k+2 ≤ 12*m →
      Integrable (K m k) ρ.toMeasure)
    (hbase : Tendsto (fun i => Probe.test ρ T n (t i) (Ratio.pole S)) U
      (𝓝 (Ratio.mass T n * ∫ κ, J κ ∂ρ.toMeasure)))
    (hlimit : ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → k+2 ≤ 12*m →
      Tendsto (fun i => Probe.test ρ T n (t i) (fun R r => twin S (R+r) r m k)) U
        (𝓝 (Ratio.mass T n * ∫ κ, K m k κ ∂ρ.toMeasure))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Transfer S ρ T n (t ∘ j) J K := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hlimit
  let I := Option {mk : ℕ × ℕ // M ≤ mk.1 ∧ 0 < mk.2 ∧ mk.2+2 ≤ 12*mk.1}
  let f (i : ℕ) : I → ℝ
    | none => Probe.test ρ T n (t i) (Ratio.pole S)
    | some coord => Probe.test ρ T n (t i) (fun R r => twin S (R+r) r coord.1.1 coord.1.2)
  let g : I → ℝ
    | none => Ratio.mass T n * ∫ κ, J κ ∂ρ.toMeasure
    | some coord => Ratio.mass T n * ∫ κ, K coord.1.1 coord.1.2 κ ∂ρ.toMeasure
  have ht : Tendsto f U (𝓝 g) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    cases k with
    | none => exact hbase
    | some mk => exact hM mk.1.1 mk.2.1 mk.1.2 mk.2.2.1 mk.2.2.2
  have : Countable I := by dsimp [I]; infer_instance
  have : (𝓝 g).IsCountablyGenerated := by rw [nhds_pi]; infer_instance
  have hcluster : NeBot (𝓝 g ⊓ map f atTop) :=
    (show NeBot (map f U) from inferInstance).mono (le_inf ht (map_mono hu))
  obtain ⟨j,hj,hfg⟩ := subseq_tendsto_of_neBot hcluster
  have hc := tendsto_pi_nhds.mp hfg
  refine ⟨j,hj,hpole,hcharge,hc none,?_⟩
  filter_upwards [eventually_ge_atTop M] with m hm k hk hmk
  exact hc (some ⟨(m,k),hm,hk,hmk⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
