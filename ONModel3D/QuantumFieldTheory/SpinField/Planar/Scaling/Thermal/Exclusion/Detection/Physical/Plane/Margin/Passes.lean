module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Passage

/-! If all weakly null readings on a patch vanish in the inserted
law, that law is uniformly absolutely continuous there. The same
condition with a bounded weight will control the corresponding
angular marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Collar
open Wall (vacuum Pair)
open Wall.Separation (Window fieldMeasure)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ} {P : ι → Pair} {Z : ι → Reading}
    {W : Ultrafilter ι} {R : ι → Set Site}

def Passes (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (D : ι → Set Site) (P : ι → Pair) (Z : ι → Reading) : Prop :=
  ∀ W : ι → Reading, (∀ i, Measurable (W i)) → (∀ i σ, |W i σ| ≤ 1) →
    (∀ᶠ i in l, DependsOn (W i) (D i)) → WeakZero h l j W →
      Tendsto (fun i => ∫ σ, Z i σ * W i σ ∂(normalizedLaw (fieldMeasure (P i))).toMeasure)
        l (𝓝 0)

theorem weak_of_small (h : Realizes ν S p u Q) (hS : IsRawField S)
    (hx : ∀ i, Valid (X i)) (ht : Tendsto (fun i => ∫ σ, X i σ ∂vacuum) l (𝓝 0)) :
    WeakZero h l j X := by
  intro F
  refine squeeze_zero_norm (fun i => ?_) (show Tendsto
    (fun i => ‖F‖ * (∫ σ, X i σ ∂vacuum)) l (𝓝 0) by simpa using ht.const_mul ‖F‖)
  have hm : Measurable (score h F (j i)) := F.continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) (Window.mesh h (j i))).1
  have hi := (hx i).int vacuum
  have hb : Integrable (fun σ => score h F (j i) σ * X i σ) vacuum :=
    hi.bdd_mul hm.aestronglyMeasurable (.of_forall fun _ => F.norm_coe_le_norm _)
  rw [Real.norm_eq_abs,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hb.abs (hi.const_mul _) fun σ => ?_)
  change |F _ * X i σ| ≤ _
  rw [abs_mul,abs_of_nonneg ((hx i).2 σ).1]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) ((hx i).2 σ).1

theorem Passes.dominates (hp : Passes h W j D P (fun _ => 1)) (hS : IsRawField S)
    (hj : Tendsto j (W : Filter ι) atTop) :
    Dominates W D (fun _ => vacuum)
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  refine Dominates.of_limits hj ?_
  intro V hv
  obtain rfl := Ultrafilter.eq_of_le hv
  intro X hx hd ht
  simpa only [Pi.one_apply,one_mul] using hp X (fun i => (hx i).1)
    (fun i => (hx i).abs) (.of_forall hd) (weak_of_small h hS hx ht)

theorem Passes.mul_add {Y : ι → Reading} {a : ι → ℝ} {b : ℝ}
    (hx : Passes h l j D P X) (hy : Passes h l j D P Y)
    (hX : ∀ i, Valid (X i)) (hY : ∀ i, Valid (Y i))
    (ha : Tendsto a l (𝓝 b)) :
    Passes h l j D P (fun i σ => a i * X i σ + Y i σ) := by
  intro R hm hr hd hw
  have ht := (ha.mul (hx R hm hr hd hw)).add (hy R hm hr hd hw)
  rw [mul_zero,add_zero] at ht
  refine ht.congr fun i => ?_
  let μ := (normalizedLaw (fieldMeasure (P i))).toMeasure
  have hi (Z : Reading) (hz : Valid Z) : Integrable (fun σ => Z σ * R i σ) μ :=
    (hz.int _).mul_bdd (hm i).aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hr i σ)
  simp_rw [add_mul,mul_assoc]
  rw [integral_add ((hi _ (hX i)).const_mul _) (hi _ (hY i)),integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin
end
