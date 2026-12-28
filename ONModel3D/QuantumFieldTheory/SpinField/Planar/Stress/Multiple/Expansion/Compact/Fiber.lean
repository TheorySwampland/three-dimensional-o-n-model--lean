module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Matched

/-! A repeated center determines a finite fiber of magnetic legs. A
coordinate increment of the center is the sum of increments on this
fiber. The formula is identical over integer and real coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open Fixed.Gap.Compact (analytic_derivatives derivatives_sum)

variable {m n : ℕ} {a : ℕ → Spacing} {x : Config 2 n}
    {H : Config 2 m → ℝ} {F : ℕ → (Fin m → Site) → ℝ}

def fiber (s : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j => s j = i

def increment {R : Type} [AddCommMonoid R] [One R] (S : Finset (Fin m))
    (i : Fin 3) : Fin m → Fin 3 → R := ∑ j ∈ S, single (j,i)

theorem increment_fiber {R : Type} [AddCommMonoid R] [One R] (s : Fin m → Fin n)
    (p : Fin n × Fin 3) : (single p (R := R)) ∘ s = increment (fiber s p.1) p.2 := by
  funext j
  simp only [increment, Finset.sum_apply, Function.comp_apply, fiber, single,
    Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

def selectPoint (s : Fin m → Fin n) : Config 2 n →L[ℝ] Config 2 m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => v ∘ s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem select_analytic (s : Fin m → Fin n) (z : Config 2 m) (x : Config 2 n) :
    AnalyticAt ℝ (fun v : Config 2 n => v ∘ s + z) x :=
  ((selectPoint s).analyticAt x).add analyticAt_const

theorem select_deriv (s : Fin m → Fin n) (z : Config 2 m) (x : Config 2 n)
    (hf : AnalyticAt ℝ H (x ∘ s + z)) (p : Fin n × Fin 3) :
    fderiv ℝ (fun v : Config 2 n => H (v ∘ s + z)) x (single p) =
      fderiv ℝ H (x ∘ s + z) (increment (fiber s p.1) p.2) := by
  have h : HasFDerivAt (fun v : Config 2 n => v ∘ s + z) (selectPoint s) x :=
    (selectPoint s).hasFDerivAt.add_const z
  change fderiv ℝ (H ∘ fun v : Config 2 n => v ∘ s + z) x (single p) = _
  rw [(hf.differentiableAt.hasFDerivAt.comp x h).fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ H (x ∘ s + z)) (increment_fiber s p)

theorem position_add (b : Spacing) (u v : Fin m → Site) :
    position b ∘ (u + v) = position b ∘ u + position b ∘ v := by
  funext i j
  simp [position, mul_add]

theorem position_fixed (ha : Vanishing a) (u : Fin m → Site) :
    Tendsto (fun j => position (a j) ∘ u) atTop (𝓝 (0 : Config 2 m)) := by
  unfold Vanishing at ha
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun t => ?_
  simpa only [Function.comp_apply, position, Pi.zero_apply, zero_mul] using
    ha.mul_const ((u i t : ℤ) : ℝ)

theorem position_offset (ha : Vanishing a) {o : ℕ → Fin m → Site}
    {z : Config 2 m} (ho : Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 z))
    (u : Fin m → Site) :
    Tendsto (fun j => position (a j) ∘ (o j + u)) atTop (𝓝 z) := by
  simpa only [position_add, add_zero] using ho.add (position_fixed ha u)

theorem position_select {o : ℕ → Fin m → Site} {z : Config 2 m}
    (ho : Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 z))
    {u : ℕ → Fin n → Site}
    (hu : Tendsto (fun j => position (a j) ∘ u j) atTop (𝓝 x)) (s : Fin m → Fin n) :
    Tendsto (fun j => position (a j) ∘ (u j ∘ s + o j)) atTop (𝓝 (x ∘ s + z)) := by
  simp only [position_add]
  exact (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hu (s i)).add ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
