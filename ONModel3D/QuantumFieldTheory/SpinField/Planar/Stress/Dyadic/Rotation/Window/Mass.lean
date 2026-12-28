module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Box

/-! # Total volume of near collisions of the projected time coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

variable {D r : ℝ} {n : ℕ}

private theorem pair_mass {ρ : Measure (Point 2)} [IsFiniteMeasure ρ] {B : ℝ}
    (E : Point 2 → Point 2 → Prop) (he : MeasurableSet {x : Point 2 × Point 2 | E x.1 x.2})
    (hb : ∀ y : Point 2, ρ.real {x | E x y} ≤ B)
    {i j : Fin (n+1)} (hij : j ≠ i) :
    (Measure.pi fun _ : Fin (n+1) => ρ).real {x | E (x i) (x j)} ≤ B * ρ.real Set.univ ^ n := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  let μ := Measure.pi fun _ : Fin n => ρ
  let π := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) i).symm
  have hp : MeasurePreserving π (ρ.prod μ) (Measure.pi fun _ => ρ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) i).symm
  let S := {x : Config 2 (n+1) | E (x i) (x j)}
  have hS : MeasurableSet S :=
    he.preimage (f := fun x : Config 2 (n+1) => (x i,x j)) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  let F := S.indicator (fun _ => (1:ℝ)) ∘ π
  have hi : Integrable F (ρ.prod μ) :=
    (hp.integrable_comp_emb π.measurableEmbedding).mpr ((integrable_const _).indicator hS)
  have hv (y : Config 2 n) : (∫ u, F (u,y) ∂ρ) ≤ B := by
    have hs : MeasurableSet {x | E x (y k)} :=
      he.preimage (f := fun x : Point 2 => (x,y k)) (measurable_id.prodMk measurable_const)
    have h (u : Point 2) : F (u,y) = {x | E x (y k)}.indicator (fun _ => (1:ℝ)) u := by
      have hm : π (u,y) ∈ S ↔ u ∈ {x | E x (y k)} := by
        simp only [S, π, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Set.mem_ofPred_eq, ← hk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      change S.indicator (fun _ => (1:ℝ)) (π (u,y)) = _
      by_cases hu : u ∈ {x | E x (y k)}
      · rw [Set.indicator_of_mem (hm.mpr hu), Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem (mt hm.mp hu), Set.indicator_of_notMem hu]
    simp only [h]
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    exact hb _
  rw [← integral_indicator_one hS, ← hp.integral_comp' _]
  change (∫ u, F u ∂ρ.prod μ) ≤ _
  rw [integral_prod_symm F hi]
  refine (integral_mono hi.integral_prod_right (integrable_const B) hv).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]
  simp only [μ, Measure.real_def, Measure.pi_univ, Fin.prod_const, ENNReal.toReal_pow]

/-- The exceptional set for a single endpoint of a plane rotation. -/
def close (n : ℕ) (t : Fin 3) (g : SpinGroup 3) (r : ℝ) : Set (Config 2 n) :=
  {x | ¬ Separated t r (turn g ∘ x)}

private def event (t : Fin 3) (g : SpinGroup 3) (r : ℝ) (i j : Fin n) : Set (Config 2 n) :=
  {x | i ≠ j ∧ |turn g (x i) t - turn g (x j) t| < r}

private theorem event_ne (t : Fin 3) (g : SpinGroup 3) (r : ℝ) {i j : Fin n}
    (h : i ≠ j) :
    event t g r i j = {x | |turn g (x i) t - turn g (x j) t| < r} := by
  ext x
  exact and_iff_right h

private theorem close_eq (n : ℕ) (t : Fin 3) (g : SpinGroup 3) (r : ℝ) :
    close n t g r = ⋃ i, ⋃ j, event t g r i j := by
  ext x
  simp [close, Separated, event]

private theorem measurable_project (t : Fin 3) (g : SpinGroup 3) :
    Measurable fun x => turn g x t :=
  (measurable_pi_apply t).comp (Root.Frame.turn_preserving g).measurable

theorem close_measurable (n : ℕ) (t : Fin 3) (g : SpinGroup 3) (r : ℝ) :
    MeasurableSet (close n t g r) := by
  rw [close_eq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases h : i ≠ j
  · rw [event_ne t g r h]
    exact measurableSet_lt
      (((measurable_project t g).comp (measurable_pi_apply i (X := fun _ => Point 2))).sub
        ((measurable_project t g).comp (measurable_pi_apply j (X := fun _ => Point 2)))).abs measurable_const
  simp [event, not_ne_iff.mp h]

private theorem event_mass (hD : 1 ≤ D) (hr : 0 ≤ r) (t : Fin 3) (g : SpinGroup 3)
    (i j : Fin n) :
    (volume.restrict (region n D)).real (event t g r i j) ≤ r * ((4*D)^3)^n := by
  have hD₀ := zero_le_one.trans hD
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i = j
    · simp only [event, h, ne_eq, not_true_eq_false, false_and, Set.ofPred_false, measureReal_empty]
      positivity
    have hne : i ≠ j := h
    let ρ := (volume : Measure (Point 2)).restrict (cube D)
    have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (cube_finite _)
    have hb : ρ.real Set.univ ≤ (4*D)^3 := by
      rw [show ρ.real Set.univ = volume.real (cube D) from measureReal_restrict_apply_univ _,
        cube_mass hD₀]
      gcongr
      norm_num
    have he : MeasurableSet {z : Point 2 × Point 2 | |turn g z.1 t - turn g z.2 t| < r} :=
      measurableSet_lt (((measurable_project t g).comp measurable_fst).sub
        ((measurable_project t g).comp measurable_snd)).abs measurable_const
    rw [region_measure]
    rw [event_ne t g r hne]
    refine (pair_mass (ρ := ρ) (fun x y => |turn g x t - turn g y t| < r)
      he (fun y => slab_mass hD hr (turn g y t) t g) hne.symm).trans ?_
    rw [pow_succ' ((4*D)^3) n, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hb _) (by positivity)

theorem close_mass (n : ℕ) (hD : 1 ≤ D) (hr : 0 ≤ r) (t : Fin 3) (g : SpinGroup 3) :
    (volume.restrict (region n D)).real (close n t g r) ≤
      (n:ℝ)^2 * (r * ((4*D)^3)^n) := by
  rw [close_eq]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun j _ => event_mass hD hr t g i j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
