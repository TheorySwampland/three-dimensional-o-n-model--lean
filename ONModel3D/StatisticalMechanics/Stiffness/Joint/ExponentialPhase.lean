module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialGraph
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound

/-! Exponential moments of the current of one coordinate rotation. The finite volume
bound holds in periodic laws with an aligned field and passes to the phase whose mean
lies on the same coordinate axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory LeeYang PhaseDiagram
open FixedCenter.Large
open FixedCenter.Large.Spectrum (Table push flow_push continuous_latticeFlow energy_push)
open QuantumFieldTheory.SpinField.Critical.Activation
open Twist
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

section Torus

variable {G : Type} [AddCommGroup G] [Fintype G] {p : Site →+ G} {i j e : Fin N} {s : ℝ}

omit [Fintype G] in
theorem abs_push_le {a : Table} (ha : ∀ x, |a x| ≤ 1)
    (hp : Set.InjOn (fun e : Site × Fin 3 => (p e.1,e.2)) (a.support : Set (Site × Fin 3)))
    (y : G × Fin 3) : |push p a y| ≤ 1 := by
  classical
  change |a.mapDomain (fun e : Site × Fin 3 => (p e.1,e.2)) y| ≤ 1
  by_cases hy : y ∈ (a.mapDomain fun e : Site × Fin 3 => (p e.1,e.2)).support
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    rw [Finsupp.mapDomain_apply' _ _ subset_rfl hp hx]
    exact ha x
  · rw [Finsupp.notMem_support_iff.mp hy, abs_zero]
    exact zero_le_one

/-- The bound in a finite periodic law with an aligned field. -/
theorem field_exp_le (hβ : 0 ≤ β) (hij : i ≠ j) (hs : 0 ≤ s) {a : Table} (ha : ∀ x, |a x| ≤ 1)
    (hp : Set.InjOn (fun e : Site × Fin 3 => (p e.1,e.2)) (a.support : Set (Site × Fin 3))) :
    (∫ σ, Real.exp (latticeFlow β i j a σ) ∂(fieldState β p e s).toMeasure) ≤
      Real.exp (β * Spectrum.energy a) := by
  have h := mean_exp_flow_le (N := N) (I := G) (u := Prod.fst) (v := FixedCenter.Large.target p)
    (J := fun _ => β) hij (fun _ => hβ) e hs (abs_push_le ha hp)
  have hq : ∑ y, push p a y ^ 2 = Spectrum.energy a := energy_push hp
  rw [← Plane.action_eq β p, ← Finset.mul_sum, hq] at h
  change mean (fun σ => action β p σ + s * total e σ) _ ≤ _ at h
  rw [mean_field] at h
  simp only [flow_push] at h
  rw [fieldState, integral_periodLaw _ _
    (F := fun σ => Real.exp (latticeFlow β i j a σ)) (continuous_latticeFlow a).rexp]
  exact h

end Torus

/-- The bound in the phase whose mean lies on a coordinate axis. -/
theorem aligned_exp_le {e i j : Fin N} (h : Face.IsMaximal β e μ) (hβ : 0 < β) (hij : i ≠ j)
    {a : Table} (ha : ∀ x, |a x| ≤ 1) :
    (∫ σ, Real.exp (latticeFlow β i j a σ) ∂μ.toMeasure) ≤ Real.exp (β * Spectrum.energy a) := by
  classical
  refine le_of_tendsto (tendsto_field_integral h hβ (continuous_latticeFlow a).rexp) ?_
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hs.eventually (quotient_eventual (a.support.image Prod.fst))] with m hm
  refine field_exp_le hβ.le hij (by positivity) ha fun x hx y hy hxy => ?_
  exact Prod.ext (hm (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (Prod.ext_iff.mp hxy).1)
      (Prod.ext_iff.mp hxy).2

/-- The same bound for the current of one coordinate rotation on prescribed bonds. -/
theorem basic_exp_le {e p q : Fin N} (h : Face.IsMaximal β e μ) (hβ : 0 < β) (hpq : p ≠ q)
    (P : Finset (Site × Fin 3)) (b : Site × Fin 3 → ℝ) (hb : ∀ x ∈ P, |b x| ≤ 1) :
    (∫ σ, Real.exp (∑ x ∈ P, b x * current β (basicRotation p q) x.2 x.1 σ) ∂μ.toMeasure) ≤
      Real.exp (β * ∑ x ∈ P, b x ^ 2) := by
  classical
  have ha (x : Site × Fin 3) : |tableOn P b x| ≤ 1 := by
    rw [tableOn, Finsupp.onFinset_apply]
    split_ifs with hx
    · exact hb x hx
    · simp
  have h1 := aligned_exp_le h hβ hpq ha
  have h2 (σ : SpinConfiguration N) : latticeFlow β p q (tableOn P b) σ =
      ∑ x ∈ P, b x * current β (basicRotation p q) x.2 x.1 σ := by
    rw [← sum_tableOn P b (fun x s => s * current β (basicRotation p q) x.2 x.1 σ)
      (fun x => zero_mul _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [current, inner_basicRotation_left, wedge]
    ring
  have h3 : Spectrum.energy (tableOn P b) = ∑ x ∈ P, b x ^ 2 :=
    sum_tableOn P b (fun _ s => s ^ 2) fun _ => zero_pow two_ne_zero
  simp only [h2, h3] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
