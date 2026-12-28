module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition

/-! # Partition of the continuum readout into actual lattice cells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (embed normalization)
open Real
variable {ν : Law} {R N : ℝ} {f : Weight}

theorem WindowBound.integrable (hf : WindowBound N f) : Integrable f := by
  have he : f = (cube (exp N)).indicator f := by
    ext x
    by_cases hx : x ∈ cube (exp N)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hf.support x hx]
  have hi : IntegrableOn f (cube (exp N)) := by
    refine (integrableOn_const (cube_finite _) (C := exp N)).mono'
      hf.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Real.norm_eq_abs _).le.trans (hf.bound x)
  exact he.symm ▸ (integrable_indicator_iff (cube_measurable _)).mpr hi

def fiber (R : ℝ) (z : Site) : Set (Point 2) := {x | site R x = z}

private theorem fiber_measurable (R : ℝ) (z : Site) : MeasurableSet (fiber R z) :=
  (measurable_site R) (measurableSet_singleton z)

private theorem fiber_cube (hR : 0 < R) (z : Site) {t : Point 2}
    (ht : t ∉ Metric.sphere (0 : Point 2) (1/2)) :
    R⁻¹ • (embed z + t) ∈ fiber R z ↔ t ∈ Response.Cell.cube := by
  have he (i : Fin 3) : R * (R⁻¹ • (embed z + t)) i = z i + t i := by
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hR.ne']
    rfl
  rw [Response.Cell.cube, Metric.mem_closedBall, dist_zero_right]
  change site R _ = z ↔ _
  constructor
  · intro hv
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => ?_
    have hb := site_error R (R⁻¹ • (embed z + t)) i
    rw [hv, he, show (z i : ℝ) - (z i + t i) = -t i by ring, abs_neg] at hb
    exact (Real.norm_eq_abs _).le.trans hb
  · intro hv
    rw [Metric.mem_sphere, dist_zero_right] at ht
    have hb := lt_of_le_of_ne hv ht
    funext i
    apply nearest_eq
    rw [he, add_sub_cancel_left]
    exact (Real.norm_eq_abs _).symm.trans_lt ((norm_le_pi_norm t i).trans_lt hb)

/-- The Jacobian is exactly the cell-volume factor in the field unit.
The tie convention is irrelevant since the boundary sphere has zero volume. -/
theorem fiber_integral (hR : 0 < R) (f : Weight) (z : Site) :
    R ^ 3 * (∫ x in fiber R z, f x) =
      ∫ t in Response.Cell.cube, f (R⁻¹ • (embed z + t)) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hs : ∀ᵐ t ∂volume, t ∉ Metric.sphere (0 : Point 2) (1/2) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere volume (0 : Point 2) (1/2)
  let A := (fiber R z).indicator f
  have he := Measure.integral_comp_inv_smul_of_nonneg volume A hR.le
  rw [hd, smul_eq_mul] at he
  rw [← integral_indicator (fiber_measurable _ _), ← he,
    ← integral_add_left_eq_self (fun x => A (R⁻¹ • x)) (embed z),
    ← integral_indicator Response.Cell.compact_cube.measurableSet]
  refine integral_congr_ae (hs.mono fun t ht => ?_)
  by_cases hx : t ∈ Response.Cell.cube
  · rw [Set.indicator_of_mem hx]
    exact Set.indicator_of_mem ((fiber_cube hR z ht).mpr hx) f
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_of_notMem (mt (fiber_cube hR z ht).mp hx) f

def coefficient (ν : Law) (R : ℝ) (f : Weight) (z : Site) : ℝ :=
  normalization ν R * ∫ t in Response.Cell.cube, f (R⁻¹ • (embed z + t))

theorem read_eq (ν : Law) (hR : 0 < R) (hf : Integrable f) (i : Fin 2)
    (σ : SpinConfiguration 2) :
    read ν R f i σ = ∑' z, coefficient ν R f z * (σ z).val i := by
  let F := fun x => f x * (magneticUnit ν R * (σ (site R x)).val i)
  have hF : Integrable F := by
    have hm := (spin_measurable i).comp ((measurable_const (a := σ)).prodMk (measurable_site R))
    have hi := hf.bdd_mul hm.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => spin_le σ (site R x) i)
    refine (hi.const_mul (magneticUnit ν R)).congr ?_
    filter_upwards with x
    simp only [F, Function.comp_apply]
    ring
  have hd : Pairwise (Function.onFun Disjoint (fiber R)) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun x hx hy =>
      hab ((show site R x = a from hx).symm.trans hy)
  have hu : ⋃ z, fiber R z = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨site R x, rfl⟩
  have hs := integral_iUnion (fiber_measurable R) hd hF.integrableOn
  rw [hu, setIntegral_univ] at hs
  refine hs.trans (tsum_congr fun z => ?_)
  have he : (∫ x in fiber R z, F x) =
      (∫ x in fiber R z, f x) * (magneticUnit ν R * (σ z).val i) := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun (fiber_measurable _ _) fun x hx =>
      by unfold F; rw [show site R x = z from hx]
  rw [he, magneticUnit, coefficient, ← fiber_integral hR]
  ring

theorem read_eq_field (ν : Law) (hR : 0 < R) (hf : Integrable f)
    {S : Finset Site} {w : Site → ℝ} (hw : ∀ z, coefficient ν R f z = w z)
    (hS : ∀ z, w z ≠ 0 → z ∈ S) (i : Fin 2) :
    read ν R f i = Signal.field S w i := by
  funext σ
  rw [read_eq ν hR hf]
  simp only [hw]
  exact tsum_eq_sum (fun z hz => by rw [not_not.mp (mt (hS z) hz), zero_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
