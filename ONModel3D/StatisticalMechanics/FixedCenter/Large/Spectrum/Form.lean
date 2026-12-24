module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Limit
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The curvature in the isotropic state as a symmetric bilinear form on
finitely supported tables, and its approximation by periodic prisms,
center/predict.md, lines 47–80. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter MeasureTheory PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

abbrev Table : Type := Site × Fin 3 →₀ ℝ

/-- The sum of the squares of a finitely supported function. -/
def energy {X : Type*} (f : X →₀ ℝ) : ℝ := f.sum fun _ x => x^2

theorem energy_nonneg {X : Type*} (f : X →₀ ℝ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

section Push

variable {X Y : Type*} [Fintype Y] {g : X → Y}

theorem sum_push (f : X →₀ ℝ) (h : Y → ℝ) :
    ∑ y, f.mapDomain g y * h y = f.sum fun x a => a * h (g x) := by
  classical
  rw [← Finsupp.sum_mapDomain_index (h := fun y a => a * h y) (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _),Finsupp.sum_fintype _ _ fun _ => zero_mul _]

theorem sum_push_sq {f : X →₀ ℝ} (hg : Set.InjOn g (f.support : Set X)) (h : Y → ℝ) :
    ∑ y, f.mapDomain g y^2 * h y = f.sum fun x a => a^2 * h (g x) := by
  classical
  have h1 : ∑ y, f.mapDomain g y^2 * h y =
      ∑ y ∈ f.support.image g, f.mapDomain g y^2 * h y := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
    have h0 : f.mapDomain g y = 0 := Finsupp.notMem_support_iff.mp fun h' =>
      hy (Finsupp.mapDomain_support h')
    rw [h0,sq,zero_mul,zero_mul]
  rw [h1,Finset.sum_image hg]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finsupp.mapDomain_apply' _ _ subset_rfl hg hx]

theorem energy_push {f : X →₀ ℝ} (hg : Set.InjOn g (f.support : Set X)) :
    ∑ y, f.mapDomain g y^2 = energy f := by
  have h := sum_push_sq hg fun _ => 1
  simp only [mul_one] at h
  exact h

end Push

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

/-- The table induced on a quotient. -/
def push (p : Site →+ T) (a : Table) : T × Fin 3 → ℝ :=
  a.mapDomain fun e : Site × Fin 3 => (p e.1,e.2)

theorem flow_push (a : Table) (η : T → Spin N) :
    flow Prod.fst (target p) (fun _ => β) i j (push p a) η =
      latticeFlow β i j a (extendPeriod p η) := by
  have h := sum_push (g := fun e : Site × Fin 3 => (p e.1,e.2)) a
    (fun e : T × Fin 3 => β * wedge i j (η e.1) (η (target p e)))
  rw [flow,latticeFlow]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h.trans (Finset.sum_congr rfl
    fun e _ => ?_))
  · unfold push
    ring
  · simp only [target,extendPeriod,map_add]
    ring

theorem cost_push {a : Table}
    (ha : Set.InjOn (fun e : Site × Fin 3 => (p e.1,e.2)) (a.support : Set (Site × Fin 3)))
    (η : T → Spin N) : cost Prod.fst (target p) (fun _ => β) i j (push p a) η =
      latticeCost β i j a (extendPeriod p η) := by
  have h := sum_push_sq ha (fun e : T × Fin 3 => β * contact i j (η e.1) (η (target p e)))
  rw [cost,latticeCost]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h.trans (Finset.sum_congr rfl
    fun e _ => ?_))
  · unfold push
    ring
  · simp only [target,extendPeriod,map_add]
    ring

theorem continuous_latticeFlow (a : Table) : Continuous (latticeFlow (N := N) β i j a) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_bondCurrent e)

theorem continuous_latticeCost (a : Table) : Continuous (latticeCost (N := N) β i j a) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_bondContact e)

theorem curvature_push {a : Table}
    (ha : Set.InjOn (fun e : Site × Fin 3 => (p e.1,e.2)) (a.support : Set (Site × Fin 3))) :
    torusCurvature β p i j (push p a) =
      (∫ η, latticeCost β i j a (extendPeriod p η) ∂(torusLaw N β p).toMeasure) -
        ∫ η, (latticeFlow β i j a (extendPeriod p η))^2 ∂(torusLaw N β p).toMeasure := by
  rw [torusCurvature,curvature,mean_action,mean_action]
  simp only [flow_push,cost_push ha]

end Torus

theorem injOn_bond (S : Finset (Site × Fin 3)) :
    ∀ᶠ z : ℕ × ℕ in atTop, Set.InjOn (fun e : Site × Fin 3 => (sideMap z e.1,e.2))
      (S : Set (Site × Fin 3)) := by
  classical
  filter_upwards [injOn_sideMap (S.image Prod.fst)] with z hz x hx y hy h
  have h1 := hz (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (Prod.ext_iff.mp h).1
  exact Prod.ext h1 (Prod.ext_iff.mp h).2

theorem tendsto_curvature (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (a : Table) :
    Tendsto (fun z : ℕ × ℕ => torusCurvature β (sideMap z) i j (push (sideMap z) a)) atTop
      (𝓝 (latticeCurvature β i j a)) := by
  have h1 := tendsto_reading hβ hz (continuous_latticeCost (N := N) (β := β) (i := i) (j := j) a)
  have h2 := tendsto_reading hβ hz
    ((continuous_latticeFlow (N := N) (β := β) (i := i) (j := j) a).pow 2)
  refine (h1.sub h2).congr' ?_
  filter_upwards [injOn_bond a.support] with z ha
  exact (curvature_push ha).symm

/-- The kernel of the lattice curvature. -/
def kernel (β : ℝ) (i j : Fin N) (e f : Site × Fin 3) : ℝ :=
  (if e = f then β * ∫ σ, bondContact i j e σ ∂(isotropicState N β).toMeasure else 0) -
    β^2 * ∫ σ, bondCurrent i j e σ * bondCurrent i j f σ ∂(isotropicState N β).toMeasure

/-- The bilinear form of the lattice curvature. -/
def form (β : ℝ) (i j : Fin N) : Table →ₗ[ℝ] Table →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun e => Finsupp.linearCombination ℝ fun f => kernel β i j e f

theorem form_apply (a b : Table) :
    form β i j a b = a.sum fun e x => x * b.sum fun f y => y * kernel β i j e f := by
  rw [form,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.smul_apply,Finsupp.linearCombination_apply,smul_eq_mul]
  rfl

theorem form_symm (a b : Table) : form β i j a b = form β i j b a := by
  have hk (e f : Site × Fin 3) : kernel β i j e f = kernel β i j f e := by
    unfold kernel
    congr 1
    · by_cases h : e = f
      · subst h; rfl
      · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    · simp only [mul_comm (bondCurrent i j e _)]
  rw [form_apply,form_apply]
  simp only [Finsupp.sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  rw [hk]
  ring

theorem form_self (a : Table) : form β i j a a = latticeCurvature β i j a := by
  classical
  let π := (isotropicState N β).toMeasure
  have hi (e f : Site × Fin 3) : Integrable (fun σ : SpinConfiguration N =>
      (β^2 * (a e * a f)) * (bondCurrent i j e σ * bondCurrent i j f σ)) π :=
    (continuous_const.mul ((continuous_bondCurrent e).mul
      (continuous_bondCurrent f))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : ∫ σ, latticeCost β i j a σ ∂π =
      ∑ e ∈ a.support, a e^2 * (β * ∫ σ, bondContact i j e σ ∂π) := by
    have h0 (e : Site × Fin 3) : Integrable (fun σ : SpinConfiguration N =>
        (β * a e^2) * bondContact i j e σ) π :=
      (continuous_const.mul (continuous_bondContact e)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine (integral_finsetSum _ fun e _ => h0 e).trans (Finset.sum_congr rfl fun e _ => ?_)
    rw [integral_const_mul]
    ring
  have hf : ∫ σ, (latticeFlow β i j a σ)^2 ∂π = ∑ e ∈ a.support, ∑ f ∈ a.support,
      β^2 * (a e * a f) * ∫ σ, bondCurrent i j e σ * bondCurrent i j f σ ∂π := by
    have he (σ : SpinConfiguration N) : (latticeFlow β i j a σ)^2 =
        ∑ e ∈ a.support, ∑ f ∈ a.support,
          (β^2 * (a e * a f)) * (bondCurrent i j e σ * bondCurrent i j f σ) := by
      rw [latticeFlow,Finsupp.sum,sq,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
      unfold bondCurrent
      ring
    simp only [he]
    rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => hi e f]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ fun f _ => hi e f]
    exact Finset.sum_congr rfl fun f _ => integral_const_mul _ _
  rw [latticeCurvature,hc,hf,form_apply,Finsupp.sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finsupp.sum]
  have hd : ∑ f ∈ a.support, a f * (if e = f then
      β * ∫ σ, bondContact i j e σ ∂π else 0) = a e * (β * ∫ σ, bondContact i j e σ ∂π) := by
    rw [Finset.sum_eq_single_of_mem e he fun f _ hf => by rw [ite_eq_right hf.symm,mul_zero],
      ite_eq_left rfl]
  simp only [kernel,mul_sub,Finset.sum_sub_distrib]
  rw [hd,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun f _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
