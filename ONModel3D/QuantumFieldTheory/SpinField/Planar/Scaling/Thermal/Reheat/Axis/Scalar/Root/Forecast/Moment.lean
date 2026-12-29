module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Nest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.Linarith

/-! Finite magnetic combinations have ordinary local Hilbert-space
realizations. Their second moments and mixed window readings pass
to the moving field limit in the same magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Infrared.Moving
open Planar.Recovery.Layer.Match.Sphere (Row unit scale_support)
open Stress.Shear
open Stress.Shear.Net (localSpace)
open Stress.Multiple.Expansion.Window (placeTest)
open Stress.Geometry (interaction_radius radius_smul)
open Uniqueness.Rank.Radial.Wall (RealizesRow)
open scoped Topology InnerProductSpace BoundedContinuousFunction

/-- One finite table realizes the sum of all the selected magnetic readings. -/
def row (p : Expansion) : Row where
  index := (X : ↥p.support) × Fin X.val.n
  color i := i.1.val.color i.2
  test i := i.1.val.test i.2
  rule w := ∑ X : ↥p.support, p X.val * X.val.rule (fun i => w ⟨X,i⟩)
  continuous := continuous_finsetSum _ fun X _ =>
    continuous_const.mul (X.val.continuous.comp (continuous_pi fun i =>
      continuous_apply (⟨X,i⟩ : (Y : ↥p.support) × Fin Y.val.n)))

theorem row_map_apply (p : Expansion) (g : RealTest → RealTest) (ω : Field 2) :
    ((row p).map g).apply ω = ∑ X ∈ p.support, p X * (X.row.map g).apply ω :=
  Finset.sum_coe_sort p.support fun X => p X * (X.row.map g).apply ω

theorem row_apply (p : Expansion) (ω : Field 2) :
    (row p).apply ω = ∑ X ∈ p.support, p X * X.row.apply ω :=
  row_map_apply p id ω

private theorem row_compact (p : Expansion) : (row p).compact :=
  fun i => (i.1.val.inside i.2).1

private theorem row_bound (p : Expansion) (g : RealTest → RealTest) (ω : Field 2) :
    |((row p).map g).apply ω| ≤ ∑ X ∈ p.support, |p X| := by
  rw [row_map_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (X.bound _)

theorem evaluate_eq_sample {S : LatticeFamily} (hS : IsRawField S) (a z : Spacing)
    (p : Expansion) : evaluate hS a z p = sample hS a z (row p) := by
  ext σ
  simp only [evaluate,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,sample,ContinuousMap.coe_mk,row_apply]

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Q : FieldLaw 2}

private theorem pair_limit (h : Realization S b a z Q) (hS : IsRawField S)
    {X Y : Row} {C D : ℝ} (hx : ∀ ω, |X.apply ω| ≤ C) (hy : ∀ ω, |Y.apply ω| ≤ D) :
    Tendsto (fun k => Infrared.pairing (XY.freeState (b k)) (sample hS (a k) (z k) X)
      (sample hS (a k) (z k) Y)) atTop (𝓝 (Row.pair (unitLaw Q) X Y)) := by
  let G : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => X.apply ω * Y.apply ω) (X.continuous_apply.mul Y.continuous_apply) (C*D) fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hx ω) (hy ω) (abs_nonneg _) ((abs_nonneg _).trans (hx ω))
  have hl := fieldLimit_map_smul h.field (tendsto_const_nhds (x := Real.sqrt 2))
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl.1 G).congr fun k => ?_
  rw [ProbabilityMeasure.toMeasure_map,integral_map (continuous_const_smul _).aemeasurable
    G.continuous.aestronglyMeasurable,law,ProbabilityMeasure.toMeasure_map]
  exact integral_map ((lattice_scaled hS (fun _ => z k)) (a k)).1.aemeasurable
    (G.continuous.comp (continuous_const_smul (Real.sqrt 2))).aestronglyMeasurable

private theorem realize_at (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q)) (p : Expansion) (Δ : ℝ) (r : Spacing)
    {R : ℝ} (hR : 16 * r.val ≤ R) :
    ∃ u : localSpace (unitLaw Q) 0 R,
      RealizesRow ((row p).shrink Δ r) (u : Net.Space (unitLaw Q)) ∧
      Tendsto (fun k => ∫ σ, (evaluate hS (scaledMesh r (a k)) (scaledUnit Δ r (z k)) p σ)^2
        ∂(XY.freeState (b k)).toMeasure) atTop (𝓝 (‖u‖^2)) ∧
      ∀ (Y : Row) (D : ℝ), (∀ ω, |Y.apply ω| ≤ D) →
        ∀ v : Net.Space (unitLaw Q), RealizesRow Y v →
          Tendsto (fun k => Infrared.pairing (XY.freeState (b k))
            (evaluate hS (scaledMesh r (a k)) (scaledUnit Δ r (z k)) p)
            (sample hS (a k) (z k) Y)) atTop (𝓝 ⟪(u : Net.Space (unitLaw Q)),v⟫_ℝ) := by
  let X := (row p).shrink Δ r
  let C := ∑ A ∈ p.support, |p A|
  have hb (ω : Field 2) : |X.apply ω| ≤ C := row_bound p (placeTest Δ r 0) ω
  have hI (i : X.index) : Net.Inside 0 R (componentTest (X.color i) (X.test i)) := by
    refine Net.Law.inside_component _ ((row_compact p).move Δ r 0 i) fun y hy => ?_
    obtain ⟨x,hx,rfl⟩ := scale_support Δ r (row_compact p i) hy
    rw [sub_zero,interaction_radius,radius_smul r.property.le]
    have hz := mul_lt_mul_of_pos_left (annular_radius ((i.1.val.inside i.2).2 hx)) r.property
    exact hz.trans_le (by rwa [mul_comm r.val])
  have hm : MemLp X.apply 2 (unitLaw Q).toMeasure :=
    MemLp.of_bound X.continuous_apply.aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  let u : localSpace (unitLaw Q) 0 R :=
    ⟨hm.toLp _,Net.Law.local_mem hr hI X.continuous.measurable hm⟩
  have hu : RealizesRow X (u : Net.Space (unitLaw Q)) := hm.coeFn_toLp
  have he (k : ℕ) : evaluate hS (scaledMesh r (a k)) (scaledUnit Δ r (z k)) p =
      sample hS (a k) (z k) X :=
    (evaluate_eq_sample _ _ _ _).trans (sample_scale hS (a k) (z k) (row_compact p) Δ r)
  refine ⟨u,hu,?_,?_⟩
  · change Tendsto _ _ (𝓝 (‖(u : Net.Space (unitLaw Q))‖^2))
    rw [← real_inner_self_eq_norm_sq,hu.inner hu]
    have ht := pair_limit h hS hb hb
    simp_rw [← he] at ht
    simpa only [Infrared.pairing,← sq] using ht
  · intro Y D hy v hv
    rw [hu.inner hv]
    simpa only [he] using pair_limit h hS hb hy

theorem realize_scaled (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q)) (p : Expansion) (Δ : ℝ) (r : Spacing)
    (hr32 : r.val ≤ 1/32) :
    ∃ u : localSpace (unitLaw Q) 0 1,
      RealizesRow ((row p).shrink Δ r) (u : Net.Space (unitLaw Q)) ∧
      Tendsto (fun k => ∫ σ, (evaluate hS (scaledMesh r (a k)) (scaledUnit Δ r (z k)) p σ)^2
        ∂(XY.freeState (b k)).toMeasure) atTop (𝓝 (‖u‖^2)) ∧
      ∀ (Y : Row) (D : ℝ), (∀ ω, |Y.apply ω| ≤ D) →
        ∀ v : Net.Space (unitLaw Q), RealizesRow Y v →
          Tendsto (fun k => Infrared.pairing (XY.freeState (b k))
            (evaluate hS (scaledMesh r (a k)) (scaledUnit Δ r (z k)) p)
            (sample hS (a k) (z k) Y)) atTop (𝓝 ⟪(u : Net.Space (unitLaw Q)),v⟫_ℝ) :=
  realize_at h hS hr p Δ r (by linarith only [hr32])

theorem realize (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q)) (p : Expansion) :
    ∃ u : localSpace (unitLaw Q) 0 16,
      RealizesRow (row p) (u : Net.Space (unitLaw Q)) ∧
      Tendsto (fun k => ∫ σ, (evaluate hS (a k) (z k) p σ)^2 ∂(XY.freeState (b k)).toMeasure)
        atTop (𝓝 (‖u‖^2)) ∧
      ∀ (Y : Row) (D : ℝ), (∀ ω, |Y.apply ω| ≤ D) →
        ∀ v : Net.Space (unitLaw Q), RealizesRow Y v →
          Tendsto (fun k => Infrared.pairing (XY.freeState (b k))
            (evaluate hS (a k) (z k) p) (sample hS (a k) (z k) Y))
            atTop (𝓝 ⟪(u : Net.Space (unitLaw Q)),v⟫_ℝ) := by
  have ha (a' : Spacing) : scaledMesh unit a' = a' := Subtype.ext (div_one _)
  have hz (z' : Spacing) : scaledUnit 0 unit z' = z' := Subtype.ext (by simp [scaledUnit])
  simpa only [ha,hz,Row.shrink_unit] using realize_at h hS hr p 0 unit (by norm_num [unit])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
