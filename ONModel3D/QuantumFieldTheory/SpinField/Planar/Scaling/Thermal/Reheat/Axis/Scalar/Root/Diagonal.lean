module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Family

/-! A microscopic observable whose limit agrees on all realizations
of each law induces a continuous observable on the family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

theorem continuous_of_rows {E : Type*} [MetricSpace E] {S : LatticeFamily} {η c C : ℝ}
    {K : Set (FieldLaw 2)} [FirstCountableTopology K] (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hsub : K ⊆ family S)
    {V : Length.Band → Spacing → Spacing → E} {A : K → E}
    (ht : ∀ (x : K) (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z x →
        Tendsto (fun n => V (b n) (a n) (z n)) atTop (𝓝 (A x))) :
    Continuous A := by
  refine continuous_iff_seqContinuous.mpr fun Y P hY => ?_
  have hx (i : ℕ) : ∃ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z (Y i) := hsub (Y i).property
  choose b a z hr using hx
  let W i j := law (XY.freeState (b i j)) S (fun _ => z i j) (a i j)
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hu (i : ℕ) : ∀ᶠ j in atTop, Upper (W i j) D :=
    eventually_upper hS (hr i).field hD (hb _ _ _ _ (hr i))
  obtain ⟨good, hok, hdiag⟩ :=
    Upper.diagonal hu (fun i => (hr i).field.1) (tendsto_subtype_rng.mp hY)
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ j, good i j ∧ (a i j).val ≤ ε i ∧
      |(a i j).val⁻¹ * m (b i j)| ≤ ε i ∧
      dist ((z i j).val ^ 2 * axial (XY.freeState (b i j)) (meshRadius (a i j))) 1 ≤ ε i ∧
      dist (V (b i j) (a i j) (z i j)) (A (Y i)) ≤ ε i := by
    have hp : 0 < ε i := by unfold ε; positivity
    have hm := (hr i).mass.abs
    rw [abs_zero] at hm
    have hv := ht (Y i) (b i) (a i) (z i) (hr i)
    exact ((hok i).and ((Tendsto.eventually_le_const hp (hr i).fine).and
      ((hm.eventually_le_const hp).and
        (((tendsto_iff_dist_tendsto_zero.mp (hr i).unit).eventually_le_const hp).and
          ((tendsto_iff_dist_tendsto_zero.mp hv).eventually_le_const hp))))).exists
  choose k hk ha hm hunit hv using hs
  have h : Realization S (fun i => b i (k i)) (fun i => a i (k i))
      (fun i => z i (k i)) P := by
    refine ⟨squeeze_zero (fun i => (a i (k i)).property.le) ha hε, ?_, ?_, hdiag k hk⟩
    · exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hm i)) hε
    · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hunit hε)
  exact (ht P _ _ _ h).congr_dist (squeeze_zero (fun _ => dist_nonneg) hv hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
