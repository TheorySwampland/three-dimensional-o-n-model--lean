module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Perimeter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional

/-! The mark of a block reads its own neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable {c v : Site} {L : ℕ} {J : Finset Site}

private theorem read_eq {D : Finset Site} {p q : Grid.Law}
    (h : ∀ {f : Observable} {A : ℝ}, Gap.Report.Test f A → DependsOn f (D : Set Site) →
      (∫ σ, f σ ∂p.toMeasure) = ∫ σ, f σ ∂q.toMeasure) :
    p.toMeasure.map (LayerBridge.Exterior.read D) = q.toMeasure.map (LayerBridge.Exterior.read D) := by
  apply Measure.ext
  intro s hs
  let g : Pattern 2 D → ℝ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  have hb (x : Pattern 2 D) : |g x| ≤ 1 := by
    simp only [g,Set.indicator]
    split <;> simp
  have he (μ : Grid.Law) : μ.toMeasure.map (LayerBridge.Exterior.read D) s =
      ENNReal.ofReal (∫ σ, g (LayerBridge.Exterior.read D σ) ∂μ.toMeasure) := by
    rw [← ofReal_measureReal (measure_ne_top (μ.toMeasure.map (LayerBridge.Exterior.read D)) s),
      ← integral_indicator_one hs]
    exact congrArg ENNReal.ofReal
      (integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read D).measurable hg.stronglyMeasurable)
  rw [he,he]
  apply congrArg ENNReal.ofReal
  exact h (A := 1) ⟨hg.comp (LayerBridge.Exterior.continuous_read D).measurable,fun _ => hb _⟩
    (fun σ τ hστ => congrArg g (funext fun x => hστ x x.property))

variable {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

theorem pinned_depends (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ pinsets v) :
    DependsOn (fun σ => (pinned β c L S hS y v J σ).toMeasure.map (LayerBridge.Exterior.read (tile c L v)))
      (↑(region c L J ∪ ring c L v) : Set Site) := by
  intro σ τ he
  refine read_eq ?_
  intro f A hf hd
  have ht := hd.mono (Finset.coe_subset.mpr (tile_free hj))
  rw [free_eq] at ht
  rw [pinned,pinned,free_eq]
  exact Posterior.conditioned_local S hS y (boundary c L _)
    (fun x hx => he x (pin_collar _ _ _ _ hx)) (fun u => (hlocal u).dichotomy c _) hf ht

theorem reference_depends (c : Site) (L : ℕ) (v : Site) (J : Finset Site) :
    DependsOn (reference β c L S hS y v J) (region c L J : Set Site) := by
  intro σ τ he
  have hr : LayerBridge.Exterior.read (region c L J) σ = LayerBridge.Exterior.read (region c L J) τ :=
    funext fun i => he i.val i.property
  apply Subtype.ext
  simp only [reference,referencePrior,hr]

theorem localGap_depends (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ pinsets v) :
    DependsOn (localGap β c L S hS y v J) (ball c L v 4 : Set Site) := by
  intro σ τ he
  have ho := Finset.coe_subset.mpr (observed_subset c L hj)
  have hp := (pinned_depends (β := β) S hS y hlocal hj).mono ho he
  have hr := (reference_depends (β := β) S hS y c L v J).mono
    ((Finset.coe_subset.mpr Finset.subset_union_left).trans ho) he
  rw [localGap,localGap,hp,hr]

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)
    (v : Site)

variable (β) in
def mark (σ : SpinConfiguration 2) : ℝ :=
  min 1 ((∑ J ∈ pinsets v, localGap β c L S hS y v J σ) / 2)

theorem mark_range (σ : SpinConfiguration 2) :
    mark β c L S hS y v σ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => localGap_nonneg ..)
    zero_le_two), min_le_left _ _⟩

theorem mark_ge {J : Finset Site} (hj : J ∈ pinsets v) (σ : SpinConfiguration 2) :
    localGap β c L S hS y v J σ ≤ 2 * mark β c L S hS y v σ := by
  have h₁ := (le_abs_self _).trans ((localGap_fixed (β := β) c L S hS y v J).2 σ)
  have h₂ := Finset.single_le_sum (f := fun K => localGap β c L S hS y v K σ)
    (fun _ _ => localGap_nonneg ..) hj
  unfold mark
  rw [mul_min_of_nonneg _ _ zero_le_two,mul_one,mul_div_cancel₀ _ two_ne_zero]
  exact le_min h₁ h₂

theorem mark_depends (hlocal : ∀ u, Block.Local L (S u)) :
    DependsOn (mark β c L S hS y v) (ball c L v 4 : Set Site) := by
  intro σ τ he
  exact congrArg (fun t => min (1 : ℝ) (t / 2))
    (Finset.sum_congr rfl fun J hJ => localGap_depends S hS y hlocal hJ he)

theorem mark_test : Gap.Report.Test (mark β c L S hS y v) 1 := by
  refine ⟨measurable_const.min ((Finset.measurable_fun_sum _ (fun J _ =>
    (localGap_fixed c L S hS y v J).1)).div_const _),fun σ => ?_⟩
  exact (abs_of_nonneg (mark_range c L S hS y v σ).1).trans_le (mark_range c L S hS y v σ).2

theorem mark_ignore (z : I × Fin 2 → ℝ) (h : ∀ u, y u = z u ∨ S u = 0) :
    mark β c L S hS y v = mark β c L S hS z v := by
  funext σ
  refine congrArg (fun t => min (1 : ℝ) (t / 2)) (Finset.sum_congr rfl fun J _ => ?_)
  simp only [localGap,pinned,reference,Posterior.conditioned,post_zero_coordinates _ S hS y z h]

theorem measurable_mark {U : Type} [MeasurableSpace U] {R : U → I × Fin 2 → Observable}
    (hR : ∀ u i, Measurable (R u i))
    (hm : ∀ i, Measurable fun p : U × SpinConfiguration 2 => R p.1 i p.2)
    {z : U → SpinConfiguration 2} {Y : U → I × Fin 2 → ℝ}
    (hY : Measurable Y) (hz : Measurable z) :
    Measurable fun u => mark β c L (R u) (hR u) (Y u) v (z u) := by
  unfold mark
  exact measurable_const.min ((Finset.measurable_fun_sum _ fun J _ =>
    (localGap_test c L v J hR hm hY hz).1).div_const _)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
