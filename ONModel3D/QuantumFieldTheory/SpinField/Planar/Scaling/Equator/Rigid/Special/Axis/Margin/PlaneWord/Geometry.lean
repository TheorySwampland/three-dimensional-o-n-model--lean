module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Covariance
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Separate the time coordinates of a finite spacetime configuration from its plane coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Critical Filter MeasureTheory QFTInfra.Foundation Set
open Critical.Rotation (Plane)
open Probe (placed)
open scoped ContDiff Topology BigOperators

variable {k : ℕ}

/-- Join the separate lists of times and spatial points into an ordered spacetime configuration. -/
@[expose] def coordinates (k : ℕ) : ((Fin k → ℝ) × (Fin k → Plane)) ≃ᵐ Config 2 k :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ Plane (Fin k)).symm.trans
    (MeasurableEquiv.piCongrRight fun _ => Reading.event.toHomeomorph.toMeasurableEquiv.symm)

theorem coordinates_apply (u : Fin k → ℝ) (x : Fin k → Plane) (i : Fin k) :
    coordinates k (u,x) i = Reading.event.symm (u i,x i) := rfl

theorem coordinates_preserving (k : ℕ) : MeasurePreserving (coordinates k) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Plane (Fin k)
  have h := (volume_measurePreserving_arrowProdEquivProdArrow ℝ Plane (Fin k)).symm e
  have h' := Reading.event_preserving.symm Reading.event.toHomeomorph.toMeasurableEquiv
  exact (volume_preserving_pi (ι := Fin k) fun _ => h').comp h

theorem continuous_coordinates (k : ℕ) : Continuous (coordinates k) := by
  exact continuous_pi fun i => Reading.event.symm.continuous.comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

theorem coordinates_injective {u : Fin k → ℝ} (hu : Function.Injective u) (x : Fin k → Plane) :
    Function.Injective (coordinates k (u,x)) := fun _ _ hij =>
  hu (congrArg Prod.fst (Reading.event.symm.injective hij))

private theorem event_time_vector (s : ℝ) : Reading.event (Pi.single 0 s) = (s,0) := by
  rw [Reading.event_apply]
  refine Prod.ext (by simp) ?_
  ext i
  simp [Boundary.tail]

private theorem placed_slab_apply {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (n : ℕ) (s r : ℝ) (x : Plane) :
    placed (slabTest n hψ hc) r (Reading.event.symm (s,x)) = slabTime n (s-r) * ψ x := by
  rw [placed,SchwartzMap.compSubConstCLM_apply,slabTest,Reading.test_apply,slab,Reading.event.map_sub,
    Reading.event.apply_symm_apply,event_time_vector]
  change slabTime n (s-r) * ψ (x-0) = _
  rw [sub_zero]

variable {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))

theorem placed_compact (n : ℕ) (t : Fin k → ℝ) (i : Fin k) :
    HasCompactSupport ⇑(placed (slabTest n (hψ i) (hc i)) (t i)) :=
  (slabTest_compact n (hψ i) (hc i)).comp_homeomorph (Homeomorph.subRight (Pi.single 0 (t i)))

private theorem placed_time_support {ε : ℝ} (hε : 0 < ε) (t : Fin k → ℝ) (i : Fin k) :
    ∀ᶠ n in atTop, ∀ x ∈ tsupport ⇑(placed (slabTest n (hψ i) (hc i)) (t i)),
      |x 0 - t i| < ε := by
  filter_upwards [slabTest_support (hψ i) (hc i) ε hε] with n hn x hx
  let F := slabTest n (hψ i) (hc i)
  let b : Point 2 := Pi.single 0 (t i)
  let A (y : Point 2) := y - b
  have hA : Continuous A := continuous_id.sub continuous_const
  have hT : tsupport ⇑(placed F (t i)) ⊆ A ⁻¹' tsupport ⇑F := by
    refine closure_minimal (fun y hy => subset_tsupport F ?_) ((isClosed_tsupport _).preimage hA)
    exact hy
  have hy : A x ∈ tsupport ⇑F := hT hx
  have hh : (Reading.event (x - Pi.single 0 (t i))).1 ∈ Metric.ball 0 ε := (hn hy).1
  simpa only [Reading.event_apply,Pi.sub_apply,Pi.single_eq_same,Metric.mem_ball,Real.dist_eq,sub_zero]
    using hh

theorem placed_eventually_separate {t : Fin k → ℝ} (ht : Function.Injective t) :
    ∀ᶠ n in atTop,
      FirstZero.Ball.Separate (fun i => placed (slabTest n (hψ i) (hc i)) (t i)) := by
  have hpair (i j : Fin k) : ∀ᶠ n in atTop, i ≠ j →
      Disjoint (tsupport ⇑(placed (slabTest n (hψ i) (hc i)) (t i)))
        (tsupport ⇑(placed (slabTest n (hψ j) (hc j)) (t j))) := by
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    let ε := |t i - t j|/2
    have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr (ht.ne hij)))
    filter_upwards [placed_time_support hψ hc hε t i,placed_time_support hψ hc hε t j] with n hi hj _
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have h₁ := hi x hxi
    have h₂ := hj x hxj
    have htri := abs_sub (x 0 - t j) (x 0 - t i)
    rw [show x 0 - t j - (x 0 - t i) = t i - t j by ring] at htri
    linarith only [show 2*ε = |t i - t j| by unfold ε; ring,h₁,h₂,htri]
  exact (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)).mono fun _ h => h

/-- The product of the mass-one time mollifiers used in the simultaneous slabs. -/
@[expose] def timeWeight (n : ℕ) (t u : Fin k → ℝ) : ℝ :=
  ∏ i, slabTime n (u i - t i)

theorem timeWeight_nonneg (n : ℕ) (t u : Fin k → ℝ) : 0 ≤ timeWeight n t u :=
  Finset.prod_nonneg fun _ _ => slabTime_nonneg _ _

theorem timeWeight_mass (n : ℕ) (t : Fin k → ℝ) : (∫ u, timeWeight n t u) = 1 := by
  calc
    _ = ∏ i, ∫ s, slabTime n (s - t i) :=
      integral_fintype_prod_volume_eq_prod (fun (i : Fin k) (s : ℝ) => slabTime n (s - t i))
    _ = 1 := by simp only [integral_sub_right_eq_self,slabTime_mass,Finset.prod_const_one]

@[expose] def planeIntegral (K : Config 2 k → ℝ) (ψ : Fin k → Plane → ℝ) (t : Fin k → ℝ) : ℝ :=
  ∫ x, K (coordinates k (t,x)) * ∏ i, ψ i (x i)

/-- Fubini for the component slabs, with the volume Jacobian supplied by the coordinate equivalence. -/
theorem slab_integral (K : Config 2 k → ℝ) (n : ℕ) (t : Fin k → ℝ)
    (hi : Integrable (fun x => K x * ∏ i, placed (slabTest n (hψ i) (hc i)) (t i) (x i))) :
    (∫ x, K x * ∏ i, placed (slabTest n (hψ i) (hc i)) (t i) (x i)) =
      ∫ u, timeWeight n t u * planeIntegral K ψ u := by
  let E := coordinates k
  let F (x : Config 2 k) := K x * ∏ i, placed (slabTest n (hψ i) (hc i)) (t i) (x i)
  have hE (v : (Fin k → ℝ) × (Fin k → Plane)) :
      F (E v) = timeWeight n t v.1 * (K (E v) * ∏ i, ψ i (v.2 i)) := by
    rcases v with ⟨u,x⟩
    simp only [F,E,coordinates_apply,placed_slab_apply,Finset.prod_mul_distrib,timeWeight]
    ac_rfl
  calc
    _ = ∫ v, F (E v) := ((coordinates_preserving k).integral_comp E.measurableEmbedding F).symm
    _ = ∫ u, ∫ x, F (E (u,x)) := by
      rw [Measure.volume_eq_prod,integral_prod]
      exact (coordinates_preserving k).integrable_comp_of_integrable hi
    _ = _ := by
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only [hE,integral_const_mul,planeIntegral,E]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
