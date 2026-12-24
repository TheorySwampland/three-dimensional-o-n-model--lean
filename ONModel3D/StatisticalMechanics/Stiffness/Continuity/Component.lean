module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Momentum
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Identity

/-! The spectrum of one spin component in a reflection positive state is
nonnegative and decreases in the modulus of every momentum coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)
open scoped InnerProductSpace

theorem mem_interior {x y z : ℝ} (hx : |x| < Real.pi) (hy : |y| < Real.pi) (hz : |z| < Real.pi) :
    (![x,y,z] : Momentum) ∈ interior zone := by
  rw [interior_zone]
  intro i
  fin_cases i
  · exact abs_lt.mp hx
  · exact abs_lt.mp hy
  · exact abs_lt.mp hz

theorem ne_zero_of_coord {k : Momentum} (i : Fin 3) (h : k i ≠ 0) : k ≠ 0 :=
  fun h0 => h (congrFun h0 i)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {u : SpinSpace N}
  {F : Momentum → ℂ}

/-- One component of the spin at the origin. -/
def component (u : SpinSpace N) (σ : SpinConfiguration N) : ℝ := ⟪u,(σ 0).val⟫_ℝ

theorem continuous_component (u : SpinSpace N) : Continuous (component u) :=
  continuous_const.inner (Ward.continuous_site 0)

theorem component_local (ν : ProbabilityMeasure (SpinConfiguration N)) (u : SpinSpace N) :
    IsLocalL2 ν.toMeasure {0} (component u) :=
  ⟨(continuous_component u).measurable,
    (continuous_component u).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun σ τ h => by simp only [component,h 0 rfl]⟩

theorem component_autocov (hr : IsReflectionPositiveState ν.toMeasure) (u : SpinSpace N) :
    autocov ν.toMeasure (component u) = spinKernel ν u u := by
  have hm (x : Site) : (∫ σ, ⟪u,(σ x).val⟫_ℝ ∂ν.toMeasure) = ⟪u,magnetization ν⟫_ℝ := by
    rw [integral_inner ((Ward.continuous_site x).integrable_of_hasCompactSupport
      (.of_compactSpace _)) u,Ward.mean_site hr.stationary x]
  funext x
  unfold autocov covariance spinKernel
  have h0 : (∫ σ, component u σ ∂ν.toMeasure) = ⟪u,magnetization ν⟫_ℝ := hm 0
  have hx : (∫ σ, (component u ∘ QFTInfra.LatticeMaximalCorrelation.translate x) σ
      ∂ν.toMeasure) = ⟪u,magnetization ν⟫_ℝ := by
    refine Eq.trans ?_ (hm x)
    simp only [component,Function.comp_apply,QFTInfra.LatticeMaximalCorrelation.translate,add_zero]
  rw [h0,hx]
  simp only [component,Function.comp_apply,QFTInfra.LatticeMaximalCorrelation.translate,add_zero,
    inner_sub_right]

variable (hr : IsReflectionPositiveState ν.toMeasure) (hF : HasSymbol (spinKernel ν u u) 0 F)
include hr hF

theorem spin_axis {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {k k' : Momentum}
    (hk : k ∈ interior zone) (hk0 : k ≠ 0) (hk' : k' ∈ interior zone) (hk0' : k' ≠ 0)
    (hj : k' j = k j) (hl : k' l = k l) (hi : |k i| ≤ |k' i|) :
    0 ≤ (F k).re ∧ (F k').re ≤ (F k).re ∧
      (1 - Real.cos (k i)) * (F k).re ≤ (1 - Real.cos (k' i)) * (F k').re :=
  axis_compare hij hil hjl hr (Set.finite_singleton 0) (component_local ν u)
    (by rwa [component_autocov hr]) (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; rfl)
    hk hk0 hk' hk0' hj hl hi

theorem spin_nonneg {k : Momentum} (hk : k ∈ interior zone) (hk0 : k ≠ 0) : 0 ≤ (F k).re :=
  (spin_axis hr hF (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    hk hk0 hk hk0 rfl rfl le_rfl).1

/-- The spectrum decreases when all coordinates move away from zero. -/
theorem spin_box {k k' : Momentum} (hk : k ∈ interior zone) (hk' : k' ∈ interior zone)
    (h0 : ∀ i, k i ≠ 0) (h : ∀ i, |k i| ≤ |k' i|) : (F k').re ≤ (F k).re := by
  have he : k = ![k 0,k 1,k 2] := by funext i; fin_cases i <;> rfl
  have he' : k' = ![k' 0,k' 1,k' 2] := by funext i; fin_cases i <;> rfl
  rw [interior_zone] at hk hk'
  have ha (i : Fin 3) := abs_lt.mpr (hk i)
  have ha' (i : Fin 3) := abs_lt.mpr (hk' i)
  have h1 := (spin_axis hr hF (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    (k := ![k 0,k 1,k 2]) (k' := ![k' 0,k 1,k 2]) (mem_interior (ha 0) (ha 1) (ha 2))
    (ne_zero_of_coord 1 (h0 1)) (mem_interior (ha' 0) (ha 1) (ha 2)) (ne_zero_of_coord 1 (h0 1))
    rfl rfl (h 0)).2.1
  have h2 := (spin_axis hr hF (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide)
    (k := ![k' 0,k 1,k 2]) (k' := ![k' 0,k' 1,k 2]) (mem_interior (ha' 0) (ha 1) (ha 2))
    (ne_zero_of_coord 2 (h0 2)) (mem_interior (ha' 0) (ha' 1) (ha 2)) (ne_zero_of_coord 2 (h0 2))
    rfl rfl (h 1)).2.1
  have hne : k' 0 ≠ 0 := abs_pos.mp ((abs_pos.mpr (h0 0)).trans_le (h 0))
  have h3 := (spin_axis hr hF (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide)
    (k := ![k' 0,k' 1,k 2]) (k' := ![k' 0,k' 1,k' 2]) (mem_interior (ha' 0) (ha' 1) (ha 2))
    (ne_zero_of_coord 0 hne) (mem_interior (ha' 0) (ha' 1) (ha' 2)) (ne_zero_of_coord 0 hne)
    rfl rfl (h 2)).2.1
  rw [he,he']
  exact h3.trans (h2.trans h1)

/-- Comparison across a face diagonal, with the half-period images. -/
theorem spin_diagonal {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {k k' q q' : Momentum} (hk : k ∈ interior zone) (hk0 : k ≠ 0) (hk' : k' ∈ interior zone)
    (hk0' : k' ≠ 0) (hq : q ∈ interior zone) (hq0 : q ≠ 0) (hq' : q' ∈ interior zone)
    (hq0' : q' ≠ 0) (hkq : Opposite l k q) (hkq' : Opposite l k' q')
    (hs : k' i + k' j = k i + k j) (hl : k' l = k l)
    (hd : Real.cos (k' i - k' j) ≤ Real.cos (k i - k j)) :
    (F k').re ≤ (F k).re + (F q).re := by
  have h := diagonal_compare hij hil hjl hr (Set.finite_singleton 0) (component_local ν u)
    (by rwa [component_autocov hr])
    (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨rfl,rfl⟩)
    hk hk0 hk' hk0' hq hq0 hq' hq0' hkq hkq' hs hl hd
  linarith [spin_nonneg hr hF hq' hq0']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
