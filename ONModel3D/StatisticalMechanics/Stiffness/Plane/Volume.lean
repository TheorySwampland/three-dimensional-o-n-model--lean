module

public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mirror

/-! Transfer the plane inequality to the spins of a free region that is
symmetric under the mirror halfway between two neighboring planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum

open MeasureTheory PhaseDiagram XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (freeGraph freeGraph_charge)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position
open QuantumFieldTheory.SpinField.NonGaussian.Charge (latticeFold lattice_axis)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped InnerProductSpace

variable {β : ℝ} {Λ : Finset Site}

theorem freeGraph_weight (hβ : 0 ≤ β) (Λ : Finset Site) (η : Pattern 2 Λ) :
    angleWeight (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling 1 (points ↥Λ η) =
      weight β Λ 0 η := by
  have h := Current.angleWeight_internal .blue β (Finset.Subset.refl Λ) (points ↥Λ η)
  rw [Current.interaction_internal] at h
  rw [freeGraph_charge]
  exact h.trans (free_weight β (Finset.Subset.refl Λ) η).symm

/-- Angle averages on the free graph are expectations in the free region. -/
theorem angleAverage_free (hβ : 0 ≤ β) (Λ : Finset Site) {f : (↥Λ → Circle) → ℝ}
    (hf : Continuous f) :
    angleAverage (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling 1 f =
      ∫ σ, f (fun x => point (σ x.val)) ∂(freeLaw β Λ).toMeasure := by
  have hc : Continuous fun σ : SpinConfiguration 2 => f fun x : ↥Λ => point (σ x.val) :=
    hf.comp (continuous_pi fun x => point.continuous.comp (continuous_apply x.val))
  have hp (η : Pattern 2 Λ) :
      (fun x : ↥Λ => point (fillRegion Λ aligned η x.val)) = points ↥Λ η := by
    funext x
    rw [fillRegion, dite_eq_left x.property]
    rfl
  have he (G : (↥Λ → Circle) → ℝ) :=
    (points_preserving ↥Λ).integral_comp (points ↥Λ).measurableEmbedding G
  refine Eq.trans ?_ (integral_volumeLaw β Λ 0 aligned ⟨_, hc⟩).symm
  rw [angleAverage, XY.partition, ← he, ← he]
  simp only [finiteExpectation, ContinuousMap.coe_mk, hp, freeGraph_weight]

/-- The mirror between the planes at heights zero and one. -/
def fold (i : Fin 3) : Fold Site := latticeFold (Normal.axis i) 1

theorem fold_level (i : Fin 3) (x : Site) : (fold i).level x = 2 * x i - 1 := rfl

theorem fold_mirror (i : Fin 3) (x : Site) : (fold i).mirror x = Function.update x i (1 - x i) := by
  change (Normal.axis i).mirror 1 x = _
  rw [Normal.axis_mirror]
  rfl

theorem fold_plane {i : Fin 3} {z : Site} (hz : z i = 0) :
    (fold i).mirror z = z + Pi.single i 1 := by
  rw [fold_mirror, hz]
  funext j
  by_cases h : j = i
  · subst j
    simp [hz]
  · simp [h]

/-- The sine of the angle from the spin at `y` to the spin at `x`. -/
def sine (x y : Site) (σ : SpinConfiguration 2) : ℝ := im (point (σ x) / point (σ y))

theorem continuous_sine (x y : Site) : Continuous (sine x y) :=
  continuous_im.comp ((point.continuous.comp (continuous_apply x)).div'
    (point.continuous.comp (continuous_apply y)))

theorem volume_bound (hβ : 0 ≤ β) (i : Fin 3) (h : ∀ x ∈ Λ, (fold i).mirror x ∈ Λ)
    {S : Finset Site} (hS : ∀ z ∈ S, z i = 0) (hΛ : S ⊆ Λ) {u v : Site}
    (hu : u ∈ Λ) (hv : v ∈ Λ) (hu' : u i ≤ 0) (hv' : v i ≤ 0) :
    ∑ z ∈ S, β * |∫ σ, sine z (z + Pi.single i 1) σ * sine v u σ ∂(freeLaw β Λ).toMeasure| ≤
      ∫ σ, ⟪(σ u).val, (σ ((fold i).mirror v)).val⟫_ℝ ∂(freeLaw β Λ).toMeasure := by
  let F := (fold i).restrict h
  let g := freeGraph hβ Λ
  have hf (x : ↥Λ) : F.level x ≠ 0 := by
    change 2 * x.val i - 1 ≠ 0
    omega
  have hm := sum_abs_le (F := F) (g := g) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
    ((fold i).compatible h (lattice_axis i 1) hβ) hf
    (by change 2 * u i - 1 ≤ 0; omega) (by change 2 * v i - 1 ≤ 0; omega)
  have ht (z : ↥S) : z.val + Pi.single i 1 ∈ Λ := by
    rw [← fold_plane (hS _ z.property)]
    exact h _ (hΛ z.property)
  let b (z : ↥S) : ↥(Current.internalBonds Λ) :=
    ⟨(z.val, i), Current.mem_internal.mpr ⟨hΛ z.property, ht z⟩⟩
  have hb : Function.Injective b := fun x y e => Subtype.ext (congrArg (fun e => e.val.1) e)
  rw [angleAverage_free hβ Λ (continuous_cosine _ _)] at hm
  simp only [cosine, ← inner_eq] at hm
  refine le_trans ?_ hm
  rw [← Finset.sum_coe_sort]
  refine le_trans (Finset.sum_le_sum fun z _ => le_of_eq ?_) ((Finset.sum_map Finset.univ ⟨b, hb⟩
    _).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg fun e =>
      mul_nonneg (g.nonneg e) (abs_nonneg _)))
  change _ = β * |angleAverage g.charge g.coupling 1 fun y => flux F g (b z) y * _|
  rw [angleAverage_free hβ Λ (f := fun y => flux F g (b z) y * slip ⟨v, hv⟩ ⟨u, hu⟩ y)
    ((continuous_flux F g (b z)).mul (continuous_slip _ _))]
  refine congrArg (fun a : ℝ => β * |a|) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  have hz := hS _ z.property
  have h1 : side F (g.left (b z)) = 1 := ite_eq_left (by change 2 * z.val i - 1 ≤ 0; omega)
  have h2 : side F (g.right (b z)) = -1 := ite_eq_right (by
    change ¬ 2 * (z.val + Pi.single i 1 : Site) i - 1 ≤ 0
    rw [Pi.add_apply, Pi.single_eq_same]
    omega)
  dsimp only
  rw [flux, h1, h2]
  norm_num
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum
end
