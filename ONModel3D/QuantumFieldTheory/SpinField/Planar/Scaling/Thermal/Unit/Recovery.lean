module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond
import ONModel3D.StatisticalMechanics.CenterPlane.Wedge
import ONModel3D.StatisticalMechanics.Layer
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Tangent
import MaximalCorrelation.TwoBlock

/-! A vanishing transverse bond covariance forces zero variance. The
reflected Cauchy–Schwarz inequality first gives equality of two weighted
laws on a distant half-space. Single-bond recovery then reaches the
original bond, using only updates strictly below its layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private noncomputable def tilt : C(SpinConfiguration 2, ℝ) := bondValue 2 (0,0) + 1

private theorem tilt_nonneg (σ : SpinConfiguration 2) : 0 ≤ tilt σ :=
  neg_le_iff_add_nonneg.mp (neg_le_of_abs_le (abs_bondValue_le (0,0) σ))

private noncomputable def flat (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    C(SpinConfiguration 2, ℝ) := ContinuousMap.const _ (readings ν tilt)

private theorem equal_iff (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : C(SpinConfiguration 2, ℝ)) :
    (∫ σ, F σ ∂reweight ν.toMeasure tilt) = (∫ σ, F σ ∂reweight ν.toMeasure (flat ν)) ↔
      covariance (bondValue 2 (0,0)) F ν.toMeasure = 0 := by
  have hp (σ) : 0 ≤ flat ν σ := integral_nonneg tilt_nonneg
  have hi := (bondValue 2 (0,0)).continuous.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  rw [integral_reweight tilt_nonneg, integral_reweight hp, covariance_comm,
    ← covariance_add_const_right hi 1]
  change _ = (∫ σ, F σ * readings ν tilt ∂ν.toMeasure) ↔ covariance F tilt ν.toMeasure = 0
  rw [covariance_eq_sub (F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (tilt.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)), sub_eq_zero,
    integral_mul_const]
  rfl

private def lower (n : ℕ) : Set Site := {x | x 1 ≤ -(n : ℤ)}

private theorem below (hν : IsFreeBoundaryState betaChi ν) {n : ℕ} (hz : heatCov ν n = 0) :
    AgreesOn (reweight ν.toMeasure tilt) (reweight ν.toMeasure (flat ν)) (lower n) := by
  have hr := (NonGaussian.Threshold.reflected hν).1
  let a := Normal.axis 1
  let k := (0 : ℤ) - n
  rw [heatCov_pair hν, Normal.pair] at hz
  apply agreesOn_iff_observe.mpr
  intro S hs F
  rw [equal_iff]
  have ha : ({0, (0 : Site) + Pi.single 0 1} : Set Site) ⊆ {x | k ≤ a.ht x} :=
    fun _ hx => (sub_nonpos.mpr (Int.natCast_nonneg _)).trans (bond_plane hx)
  have hb : Set.MapsTo (a.mirror k) (S : Set Site) {x | k ≤ a.ht x} := by
    intro x hx
    have h : x 1 ≤ -(n : ℤ) := hs hx
    change k ≤ a.ht (a.mirror k x)
    rw [a.ht_mirror, Normal.axis_ht]
    unfold k
    omega
  have hf : DependsOn (observe F) (S : Set Site) :=
    fun _ _ h => congrArg F (funext fun i => h i.val i.property)
  have hc := (a.mirror_positive hr k).covariance_sq_le_of_opposite
    (a.mirror_preserving hr k) (a.mirror_involutive k)
    ((Set.finite_singleton _).insert _) ha S.finite_toSet hb
    (bond_local ν 0) (Decay.Current.local_of ν (observe F).continuous hf)
  rw [show covariance (bondValue 2 (0,0)) (fun σ => bondValue 2 (0,0) (σ ∘ a.mirror k))
    ν.toMeasure = 0 from hz, zero_mul] at hc
  exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))

private theorem advance (hν : IsFreeBoundaryState betaChi ν) {n : ℕ}
    (h : AgreesOn (reweight ν.toMeasure tilt) (reweight ν.toMeasure (flat ν)) (lower (n+1))) :
    AgreesOn (reweight ν.toMeasure tilt) (reweight ν.toMeasure (flat ν)) (lower n) := by
  apply CenterPlane.recover_region NonGaussian.Threshold.betaChi_pos h
  intro x hx hn
  let b := -(↑(n+1 : ℕ) : ℤ)
  have he : x 1 = b + 1 := by
    simp only [lower, Set.mem_ofPred_eq] at hx hn
    unfold b
    omega
  obtain ⟨y,e,hy⟩ := upper_exterior_bond (a := b-1) (by omega) he
  have hneg : y 1 < 0 := hy.inside.2.trans_lt (by unfold b; omega)
  have hg := CenterPlane.updatesAt_gibbs (NonGaussian.Threshold.state_of_free hν).gibbs y
  refine ⟨y,e,hy.mono (fun _ h => h.2), ?_, ?_⟩
  · refine hg.withDensity tilt.continuous.measurable tilt_nonneg
      (tilt.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro σ τ hστ
    have hd : ({0, (0 : Site) + Pi.single 0 1} : Set Site) ⊆ {y}ᶜ := by
      intro z hz hyz
      have h0 : 0 ≤ (Normal.axis 1).ht z := bond_plane hz
      have he' : z = y := hyz
      rw [he', Normal.axis_ht] at h0
      omega
    exact congrArg (· + (1 : ℝ)) (((bond_local ν 0).dependsOn.mono hd) hστ)
  · exact hg.withDensity (flat ν).continuous.measurable
      (fun _ => integral_nonneg tilt_nonneg)
      ((flat ν).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun _ _ _ => rfl)

theorem heatCov_zero_of_eq_zero (hν : IsFreeBoundaryState betaChi ν) {n : ℕ}
    (hz : heatCov ν n = 0) : heatCov ν 0 = 0 := by
  have aux (j : ℕ)
      (h : AgreesOn (reweight ν.toMeasure tilt) (reweight ν.toMeasure (flat ν)) (lower j)) :
      AgreesOn (reweight ν.toMeasure tilt) (reweight ν.toMeasure (flat ν)) (lower 0) := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih (advance hν h)
  have h := aux n (below hν hz)
  have hd := (bond_local ν 0).dependsOn.mono
    (show ({0, (0 : Site) + Pi.single 0 1} : Set Site) ⊆ lower 0 by
      simp [lower, Set.insert_subset_iff])
  simpa only [heatCov, Nat.cast_zero, Pi.single_zero] using
    (equal_iff ν _).mp (h (bondValue 2 (0,0)) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
