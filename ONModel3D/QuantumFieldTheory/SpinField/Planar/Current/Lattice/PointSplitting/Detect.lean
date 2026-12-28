module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Radii

/-!
# Reading a multiple of the current from two spins

Two spins on one coordinate axis see only that component of the current.
The three readings determine a vector, and each of them is bounded by the
prediction of the source at a fixed fraction of the scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ : ℝ} {n : ℕ → ℕ}
    {V : PointSource n} {H : PointSource.Family}

/-- The limit of a source is a fixed multiple of the current. -/
def Multiple (G : Mixed) (H : PointSource.Family) (τ : Point 2) : Prop :=
  ∀ (m : ℕ) (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective (withCenter y) →
    H m l (withCenter y) = ∑ i, τ i * G (m + 1) (Fin.cons (vector i) (spin ∘ l)) (withCenter y)

/-- Two points at distances one and two on the same positive axis. -/
def ray (i : Fin 3) : Config 2 2 := ![axis i, (2 : ℝ) • axis i]

theorem axis_radius (i : Fin 3) : radius (axis i : Point 2) = 1 := by
  rw [radius, Finset.sum_eq_single i (fun j _ h => by simp [axis, Pi.single_eq_of_ne h])
    (fun h => (h (Finset.mem_univ i)).elim)]
  simp [axis]

theorem axis_ne (i : Fin 3) : (axis i : Point 2) ≠ 0 := by
  intro h
  have hr := axis_radius i
  rw [h] at hr
  norm_num [radius] at hr

theorem axis_double (i : Fin 3) : axis i - (2 : ℝ) • axis i = -(axis i : Point 2) := by
  rw [two_smul]
  abel

theorem ray_injective (i : Fin 3) : Function.Injective (withCenter (ray i)) := by
  have h := axis_ne i
  have h₂ : (2 : ℝ) • (axis i : Point 2) ≠ 0 := smul_ne_zero two_ne_zero h
  have h₃ : (axis i : Point 2) ≠ (2 : ℝ) • axis i := by
    intro he
    refine h (neg_eq_zero.mp ?_)
    rw [← axis_double, ← he, sub_self]
  intro j k hjk
  fin_cases j <;> fin_cases k <;>
    first | rfl | exact (h hjk.symm).elim | exact (h hjk).elim | exact (h₂ hjk.symm).elim |
      exact (h₂ hjk).elim | exact (h₃ hjk).elim | exact (h₃ hjk.symm).elim

/-- Only the component along the axis is seen. -/
theorem ray_value (hG : HasCurrentThreePoint G Δ) (i k : Fin 3) :
    G 3 (Fin.cons (vector k) (spin ∘ ![0, 1])) (withCenter (ray i)) =
      if k = i then -(16 * Real.pi)⁻¹ else 0 := by
  have h := axis_ne i
  have h₂ : (2 : ℝ) • (axis i : Point 2) ≠ 0 := smul_ne_zero two_ne_zero h
  have h₃ : (axis i : Point 2) ≠ (2 : ℝ) • axis i := by
    intro he
    refine h (neg_eq_zero.mp ?_)
    rw [← axis_double, ← he, sub_self]
  have hl : (Fin.cons (vector k) (spin ∘ ![0, 1]) : Fin 3 → Label) =
      ![vector k, spin 0, spin 1] := by
    funext j
    fin_cases j <;> rfl
  have hy : withCenter (ray i) = ![0, axis i, (2 : ℝ) • axis i] := by
    funext j
    fin_cases j <;> rfl
  have hr : radius ((2 : ℝ) • (axis i : Point 2)) = 2 := by
    rw [Geometry.radius_smul zero_le_two, axis_radius, mul_one]
  have ho : orientation 0 1 = 1 := by simp [orientation]
  rw [hl, hy, hG 0 1 0 _ _ h.symm h₂.symm h₃ k, sub_zero, sub_zero, axis_double,
    Geometry.radius_neg, axis_radius, hr, ho, Real.one_rpow]
  have hπ := Real.pi_ne_zero
  simp only [inversion, axis_radius, hr, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl]
    simp only [axis, Pi.single_eq_same]
    field_simp
    norm_num
  · rw [ite_eq_right hk]
    simp [axis, Pi.single_eq_of_ne hk]

theorem Multiple.component {τ : Point 2} (h : Multiple G H τ) (hG : HasCurrentThreePoint G Δ)
    (i : Fin 3) : τ i = -(16 * Real.pi) * H 2 ![0, 1] (withCenter (ray i)) := by
  have hv : H 2 ![0, 1] (withCenter (ray i)) = τ i * -(16 * Real.pi)⁻¹ := by
    refine (h 2 ![0, 1] (ray i) (ray_injective i)).trans ?_
    rw [Finset.sum_eq_single i]
    · exact congrArg (τ i * ·) ((ray_value hG i i).trans (ite_eq_left rfl))
    · intro k _ hk
      exact (congrArg (τ k * ·) ((ray_value hG i k).trans (ite_eq_right hk))).trans (mul_zero _)
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hπ := Real.pi_ne_zero
  rw [hv]
  field_simp

/-- Every reading costs one prediction of the source, with a constant
which depends on the lattice state and the magnetic unit only. -/
theorem reading_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ (V : PointSource n)
      (H : PointSource.Family), V.Profile ν z H → ∀ E : ℝ,
      (∀ᶠ j in atTop, prediction (V.X j) ⌊(1 / 64 : ℝ) * n j⌋₊ ≤ E) →
        ∀ i : Fin 3, |H 2 ![0, 1] (withCenter (ray i))| ≤ Q * E := by
  obtain ⟨C, hC, hc⟩ := Compact.productControl hν ht
  have hp : Tendsto (fun k : ℕ => (mesh k).val * (⌊(1 / 64 : ℝ) * k⌋₊ : ℝ)) atTop
      (𝓝 (1 / 64)) := by
    have hh := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / 64) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [mesh_val hk, inv_mul_eq_div]
    rfl
  obtain ⟨F, hF, hf⟩ := spin_of_twist hν hS h ht mesh _ _ mesh_vanishing (by norm_num) hp
  refine ⟨C ^ 3 * F ^ 2, by positivity, ?_⟩
  intro n hn V H hH E hE i
  have hm : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  let x (j : ℕ) : Fin 3 → Site := Stencil.site (mesh (n j)) ∘ withCenter (ray i)
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 (withCenter (ray i))) :=
    Stencil.tendsto_config hm (tendsto_const_nhds (x := withCenter (ray i)))
  have hL := hH.converges tendsto_id ![0, 1] [] x _ (ray_injective i) hx
  rw [one_mul] at hL
  have ha : ∀ j : Fin 3, 1 ≤ ‖(axis i : Point 2)‖ := fun _ => by simp [axis, Pi.norm_single]
  have hsep : Pairwise fun j k : Fin 3 => 10 * ((1 / 64 : ℝ) + 1 / 64) <
      dist (withCenter (ray i) j) (withCenter (ray i) k) := by
    have h₁ : ‖(axis i : Point 2)‖ = 1 := by simp [axis, Pi.norm_single]
    have h₂ : ‖(2 : ℝ) • (axis i : Point 2)‖ = 2 := by rw [norm_smul, h₁]; norm_num
    have h₃ : dist (axis i : Point 2) ((2 : ℝ) • axis i) = 1 := by
      rw [dist_eq_norm, axis_double, norm_neg, h₁]
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
      | exact (hjk rfl).elim
      | (change _ < dist (0 : Point 2) (axis i); rw [dist_zero_left, h₁]; norm_num)
      | (change _ < dist (0 : Point 2) ((2 : ℝ) • axis i); rw [dist_zero_left, h₂]; norm_num)
      | (change _ < dist (axis i : Point 2) 0; rw [dist_zero_right, h₁]; norm_num)
      | (change _ < dist ((2 : ℝ) • (axis i : Point 2)) 0; rw [dist_zero_right, h₂]; norm_num)
      | (change _ < dist (axis i : Point 2) ((2 : ℝ) • axis i); rw [h₃]; norm_num)
      | (change _ < dist ((2 : ℝ) • (axis i : Point 2)) (axis i); rw [dist_comm, h₃]; norm_num)
  have hq : ∀ _i : Fin 3, Tendsto (fun j => ((mesh ∘ n) j).val *
      ((⌊(1 / 64 : ℝ) * n j⌋₊ : ℕ) : ℝ)) atTop (𝓝 (1 / 64)) := fun _ => hp.comp hn
  have hone := (tendsto_radius_steps hm (by norm_num) (hq 0)).eventually_ge_atTop 1
  have hb := hc.limit hC hm (r := fun _ => 1 / 64) (fun _ => by norm_num) hsep hx
    (q := fun j _ => ⌊(1 / 64 : ℝ) * n j⌋₊) hq (X := fun j => V.slots z ![0, 1] j)
    (M := Fin.cons E fun _ => F) ?_ ?_ ?_ hL
  · refine hb.trans (le_of_eq ?_)
    rw [Fin.prod_univ_succ]
    simp
    ring
  · refine .of_forall fun j k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · exact V.bounded j
    · exact (coordinate_bounded 0 _).smul _
  · filter_upwards [V.support_fraction (by norm_num : (0 : ℝ) < 1 / 64)] with j hj k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact dependsOn_box_mono hj (V.support j)
    · intro σ τ hs
      simp only [PointSource.slots, Fin.cons_succ, Transfer.magnetic, hs 0 (zero_mem_box _)]
  · filter_upwards [hE, hn.eventually hf] with j h₁ h₂ k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact h₁
    · exact h₂ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
