module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint

/-! One lattice diagonal can retain a prescribed separated word while
taking a second limit of varying-temperature fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter MeasureTheory QFTInfra.Foundation NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Length (Band)
open scoped Topology InnerProductSpace

private theorem tendsto_magnetic_kernel {S : LatticeFamily} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    {Y : ℕ → FieldLaw 2} {P : FieldLaw 2} (hY : ∀ i, Y i ∈ family S)
    (hP : Tendsto Y atTop (𝓝 P)) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) {X : ℕ → Config 2 n}
    (hi : ∀ i, Function.Injective (X i)) (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i => Equator.Magnetic.kernel (Y i) n l (X i)) atTop
      (𝓝 (Equator.Magnetic.kernel P n l x)) := by
  change ∀ i, ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z (Y i) at hY
  choose b a z hr using hY
  let W i j := law (XY.freeState (b i j)) S (fun _ => z i j) (a i j)
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hu (i) : ∀ᶠ j in atTop, Upper (W i j) D :=
    eventually_upper hS (hr i).field hD (hb _ _ _ _ (hr i))
  obtain ⟨good, hok, hd⟩ := Upper.diagonal hu (fun i => (hr i).field.1) hP
  let v i j := (z i j).val^n * spinMoment (XY.freeState (b i j)) l (Collision.cell (a i j) ∘ X i)
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ j, good i j ∧ (a i j).val ≤ ε i ∧
      |(a i j).val⁻¹ * m (b i j)| ≤ ε i ∧
      dist ((z i j).val^2 * axial (XY.freeState (b i j)) (meshRadius (a i j))) 1 ≤ ε i ∧
      dist (v i j) (Equator.Magnetic.kernel (Y i) n l (X i)) ≤ ε i := by
    have hε : 0 < ε i := by unfold ε; positivity
    have hm := (hr i).mass.abs
    rw [abs_zero] at hm
    have hv : Tendsto (v i) atTop (𝓝 (Equator.Magnetic.kernel (Y i) n l (X i))) :=
      (hr i).moving hS l (hi i) (Equator.Magnetic.rounded_limit (hr i).fine tendsto_const_nhds)
    exact ((hok i).and (((hr i).fine.eventually_le_const hε).and
      ((hm.eventually_le_const hε).and
        (((tendsto_iff_dist_tendsto_zero.mp (hr i).unit).eventually_le_const hε).and
          ((tendsto_iff_dist_tendsto_zero.mp hv).eventually_le_const hε))))).exists
  choose k hk ha hm ht hv using hs
  have hf : Vanishing (fun i => a i (k i)) :=
    squeeze_zero (fun i => (a i (k i)).property.le) ha he
  have hdiag : Realization S (fun i => b i (k i)) (fun i => a i (k i)) (fun i => z i (k i)) P :=
    ⟨hf, squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hm i)) he,
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ht he), hd k hk⟩
  have hw : Tendsto (fun i => v i (k i)) atTop (𝓝 (Equator.Magnetic.kernel P n l x)) :=
    hdiag.moving hS l hx (Equator.Magnetic.rounded_limit hf hX)
  exact hw.congr_dist (squeeze_zero (fun _ => dist_nonneg) hv he)

theorem continuous_magnetic_kernel {S : LatticeFamily} {η c C : ℝ} {K : Set (FieldLaw 2)}
    [FirstCountableTopology K] (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hK : K ⊆ family S) {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    Continuous fun Q : K => Equator.Magnetic.kernel Q n l x := by
  refine continuous_iff_seqContinuous.mpr fun Y P hP => ?_
  exact tendsto_magnetic_kernel hS hg hη hc (fun i => hK (Y i).property)
    (tendsto_subtype_rng.mp hP) l hx (fun _ => hx) tendsto_const_nhds

theorem continuous_gram {S : LatticeFamily} {η c C : ℝ} {K : Set (FieldLaw 2)}
    [FirstCountableTopology K] (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hK : K ⊆ family S) (B : ∀ Q ∈ K, Reflection Q) (p q : Probe) :
    Continuous fun Q : K =>
      ⟪(B Q Q.property).vector p, (B Q Q.property).vector q⟫_ℂ := by
  have hk := continuous_magnetic_kernel hS hg hη hc hK (Fin.append p.label q.label)
    (Rotation.chart_injective (p.positive.pair q.positive))
  exact (Complex.continuous_ofReal.comp hk).congr fun Q => ((B Q Q.property).gram p q).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
