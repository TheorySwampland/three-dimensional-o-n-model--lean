module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Record

/-!
# Joint measurability in the moving precisions

After the noise is read at fixed coordinates, the density of a mixed record
depends on the precisions through the amplitudes of the signals only. It is
therefore measurable in the precisions and in the sample together.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Budget.Trial Budget.Trial.Magnetic

variable {T : Type} [MeasurableSpace T] {v : T → Site → ℝ}

theorem tags_sum (X : ℝ) {W : Finset Site} {D : Finset White.Tag} (hd : ∀ j ∈ D, j.1 ∉ W)
    (v : Site → ℝ) (p : White.Sample) : (∑ j ∈ D ∪ tags W v, White.entry X j p) =
      (∑ j ∈ D, White.entry X j p) + ∑ z ∈ W, White.entry X (z,v z) p := by
  have h : Disjoint D (tags W v) := disjoint_left.mpr fun j hj ht => by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact hd _ hj hz
  rw [sum_union h]
  exact congrArg (_ + ·) (sum_image fun _ _ _ _ h => congrArg Prod.fst h)

/-- The density of the moving labels, with the noise read at fixed coordinates. -/
theorem measurable_moving (ν : Channel.State) (X : ℝ) (U J : Finset Site) {W : Finset Site}
    {D : Finset White.Tag} (hd : ∀ j ∈ D, j.1 ∉ W) (A : Finset Magnetic.Tag)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) :
    Measurable fun q : T × Magnetic.Sample =>
      Magnetic.density ν X U J (D ∪ tags W (v q.1)) A (still W q.2) := by
  let F (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) : Magnetic.Sample :=
    Magnetic.fill (U \ J) (still W r.1.2,r.2)
  have hF : Measurable F := (Magnetic.measurable_fill (U \ J)).comp
    (((measurable_still W).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hσ : Measurable fun r => (F r).1.1 := (measurable_fst.comp measurable_fst).comp hF
  have he (z : Site) (hz : z ∈ W) :
      Measurable fun r => White.entry X (z,v r.1.1 z) (F r).1 := by
    have h₀ (r : (T × Magnetic.Sample) × Pattern 2 (U \ J)) (x : ℝ) :
        (F r).1.2 (z,x) = r.1.2.1.2 (z,0) := by
      change r.1.2.1.2 (if z ∈ W then (z,0) else (z,x)) = _
      rw [ite_eq_left hz]
    unfold White.entry White.score
    simp only [h₀]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have h₁ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        Real.sqrt (v r.1.1 z / X) * Channel.signal z (F r).1.1 k :=
      (((hv z hz).comp (measurable_fst.comp measurable_fst)).div_const X).sqrt.mul
        ((measurable_pi_apply k).comp ((Channel.continuous_signal z).measurable.comp hσ))
    have h₂ : Measurable fun r : (T × Magnetic.Sample) × Pattern 2 (U \ J) =>
        r.1.2.1.2 (z,(0 : ℝ)) k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply (z,(0 : ℝ))).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    exact (h₁.mul h₂).sub ((h₁.pow_const 2).div_const 2)
  have hw : Measurable fun r => Magnetic.weight ν X U (D ∪ tags W (v r.1.1)) A (F r) := by
    simp only [Magnetic.weight,White.weight,tags_sum X hd]
    exact (((Budget.continuous_actual ν U).measurable.comp hσ).mul
      ((Finset.measurable_fun_sum D fun j _ =>
        (White.measurable_entry X j).comp (measurable_fst.comp hF)).add
          (Finset.measurable_fun_sum W he)).exp).mul ((measurable_factor A).comp hF)
  exact (hw.stronglyMeasurable.integral_prod_right' (ν := reference 2 (U \ J))).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable
end
