module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Uniform

/-! A fixed physical aperture can be tested along one-temperature
rows in any normalization that makes the axial reading converge to
one. The continuum reading is then continuous on the entire family
of vanishing-mass realizations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Length (Band)
open scoped Topology

/-- A microscopic reading indexed by inverse temperature and logarithmic
scale, tested without any uniformity in the aperture. -/
def Reading (S : LatticeFamily) (U : ℝ → ℝ → ℝ) (f : FieldLaw 2 → ℝ) : Prop :=
  ∀ (b : ℕ → Band) (a z : ℕ → Spacing) (Y : FieldLaw 2), Realization S b a z Y →
    Tendsto (fun i => U (b i) (-Real.log (a i).val)) atTop (𝓝 (f Y))

variable {S : LatticeFamily} {U : ℝ → ℝ → ℝ} {f : FieldLaw 2 → ℝ} {η c C : ℝ}

theorem Reading.continuousOn (hr : Reading S U f) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ContinuousOn f (family S) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro Y P hY
  have he (i : ℕ) : ∃ (b : ℕ → Band) (a z : ℕ → Spacing),
      Realization S b a z (Y i).val := (Y i).property
  choose b a z ht using he
  let X i j := law (XY.freeState (b i j)) S (fun _ => z i j) (a i j)
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hu (i) : ∀ᶠ j in atTop, Upper (X i j) D :=
    eventually_upper hS (ht i).field hD (hb _ _ _ _ (ht i))
  obtain ⟨good, hok, hd⟩ := Upper.diagonal hu (fun i => (ht i).field.1) (tendsto_subtype_rng.mp hY)
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ j, dist (U (b i j) (-Real.log (a i j).val)) (f (Y i).val) ≤ ε i ∧
      good i j ∧ (a i j).val ≤ ε i ∧
      |(a i j).val⁻¹ * m (b i j)| ≤ ε i ∧
      dist ((z i j).val ^ 2 * axial (XY.freeState (b i j)) (meshRadius (a i j))) 1 ≤ ε i := by
    have hε : 0 < ε i := by unfold ε; positivity
    have hm := (ht i).mass.abs
    rw [abs_zero] at hm
    exact (((tendsto_iff_dist_tendsto_zero.mp (hr _ _ _ _ (ht i))).eventually_le_const hε).and
      ((hok i).and ((Tendsto.eventually_le_const hε (ht i).fine).and
      ((hm.eventually_le_const hε).and
        ((tendsto_iff_dist_tendsto_zero.mp (ht i).unit).eventually_le_const hε))))).exists
  choose v hf hv ha hm hunit using hs
  have h : Realization S (fun i => b i (v i)) (fun i => a i (v i))
      (fun i => z i (v i)) P.val := by
    refine ⟨?_, ?_, ?_, hd v hv⟩
    · exact squeeze_zero (fun _ => (a _ _).property.le) ha he
    · exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hm i)) he
    · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hunit he)
  exact (hr _ _ _ _ h).congr_dist (squeeze_zero (fun _ => dist_nonneg) hf he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
