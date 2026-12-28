module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Annulus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free

/-! Restrict both sources to disjoint subsets of the same box. The
ambient finite volume can be enlarged at the original temperature,
with the annular radius and the source strength held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open LayerBridge.Capacity (exchange)
open Planar.Current (standardCurvature)
open Planar.Current.Twist (graph latticeCross_le exp_exchange)
open scoped Topology

variable {A B S Ω : Finset Site} {r : ℕ} {β t : ℝ}

def flux (S : Finset Site) (i : Fin (2 : ℕ+)) (t : ℝ) (σ : SpinConfiguration 2) : ℝ :=
  t * ∑ x ∈ S, (σ x).val i

theorem continuous_flux (S : Finset Site) (i : Fin (2 : ℕ+)) (t : ℝ) :
    Continuous (flux S i t) :=
  (continuous_finsetSum S (fun x _ =>
    (EuclideanSpace.proj i).continuous.comp (continuous_spin 2 x))).const_mul t

private def patch (Ω S : Finset Site) (t : ℝ) (x : ↥Ω) : ℝ :=
  if x.val ∈ S then t else 0

private theorem patch_nonneg (Ω S : Finset Site) (ht : 0 ≤ t) (x : ↥Ω) :
    0 ≤ patch Ω S t x := ite_nonneg ht le_rfl

private theorem patch_le (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (ht : 0 ≤ t) (x : ↥Ω) :
    patch Ω A t x + patch Ω B t x ≤ patch Ω S t x := by
  by_cases hx : x.val ∈ A
  · simp [patch,hx,ha hx,Finset.disjoint_left.mp hd hx]
  by_cases hy : x.val ∈ B
  · simp [patch,hx,hy,hb hy]
  simpa only [patch,ite_eq_right hx,ite_eq_right hy,zero_add] using
    patch_nonneg Ω S ht x

private theorem patch_eq (hs : S ⊆ Ω) (i : Fin (2 : ℕ+)) (t : ℝ) (η : Pattern 2 Ω) :
    flux S i t (fillRegion Ω XY.aligned η) = LeeYang.projection (patch Ω S t) i η := by
  simp only [flux,LeeYang.projection,patch,ite_mul,zero_mul,← Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_bij (fun x hx => ⟨x,hs hx⟩) ?_ ?_ ?_ ?_
  · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  · exact fun _ _ _ _ he => congrArg (fun x : ↥Ω => x.val) he
  · exact fun x hx => ⟨x.val,(Finset.mem_filter.mp hx).2,rfl⟩
  · intro x hx
    simp only [fillRegion,dite_eq_left (hs hx)]

private theorem mean_to_free (β : ℝ) (Ω : Finset Site) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    (∫ σ, F σ ∂(XY.freeLaw β Ω).toMeasure) =
      LeeYang.mean (exchange (N := 2) (graph Ω).left (graph Ω).right (fun _ => β))
        (fun η => F (fillRegion Ω XY.aligned η)) := by
  have he : (∫ σ, F σ ∂(XY.freeLaw β Ω).toMeasure) =
      finiteExpectation β Ω 0 (fun η => F (fillRegion Ω XY.aligned η)) :=
    integral_volumeLaw β Ω 0 XY.aligned ⟨F,hF⟩
  rw [he,finiteExpectation,LeeYang.mean,LeeYang.partition]
  simp only [exp_exchange]

private theorem estimate [Nonempty ↥Ω] (hS : S ⊆ Ω) (ha : A ⊆ S) (hb : B ⊆ S)
    (ha' : A ⊆ box r) (hb' : ∀ x ∈ B, x ∉ box (4 * r))
    (hr : 2 ≤ r) (hβ : 0 ≤ β) (hχ : β ≤ NonGaussian.betaChi) (ht : 0 ≤ t) :
    let μ := (XY.freeLaw β Ω).toMeasure
    (∫ σ, flux A 1 t σ * flux B 1 t σ ∂μ) ≤ 6 * standardCurvature r +
      ((∫ σ, flux S 1 t σ ^ 2 ∂μ) - (∫ σ, flux S 0 t σ ^ 2 ∂μ)) +
      (3 * (∫ σ, flux S 0 t σ ^ 2 ∂μ) ^ 2 - (∫ σ, flux S 0 t σ ^ 4 ∂μ)) / 6 := by
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
    hb' x hy (Critical.Cut.box_subset (by omega : r ≤ 4*r) (ha' hx))
  have hc := cross_bound (graph Ω).left (graph Ω).right (J := fun _ => β) (fun _ => hβ)
    (patch_nonneg Ω A ht) (patch_nonneg Ω B ht) (patch_le ha hb hd ht)
  have hu := latticeCross_le r hr hβ hχ (patch_nonneg Ω A ht) (patch_nonneg Ω B ht)
    (fun _ hx => ite_eq_right (fun he => hx (ha' he)))
    (fun x hx => ite_eq_right (fun he => hb' x.val he hx))
  have hA : Continuous (fun σ => flux A 1 t σ * flux B 1 t σ) :=
    (continuous_flux _ _ _).mul (continuous_flux _ _ _)
  have hT (i) (n : ℕ) : Continuous (fun σ => flux S i t σ ^ n) := (continuous_flux _ _ _).pow n
  dsimp only
  rw [mean_to_free β Ω hA,mean_to_free β Ω (hT 1 2),mean_to_free β Ω (hT 0 2),
    mean_to_free β Ω (hT 0 4)]
  simp only [patch_eq (ha.trans hS),patch_eq (hb.trans hS),patch_eq hS]
  exact hc.trans (add_le_add (add_le_add hu le_rfl) le_rfl)

/-- The constant on the right still depends on the radius only. -/
theorem infinite (ha : A ⊆ S) (hb : B ⊆ S)
    (ha' : A ⊆ box r) (hb' : ∀ x ∈ B, x ∉ box (4 * r))
    (hr : 2 ≤ r) (hβ : 0 ≤ β) (hχ : β ≤ NonGaussian.betaChi) (ht : 0 ≤ t) :
    let μ := (XY.freeState β).toMeasure
    (∫ σ, flux A 1 t σ * flux B 1 t σ ∂μ) ≤ 6 * standardCurvature r +
      ((∫ σ, flux S 1 t σ ^ 2 ∂μ) - (∫ σ, flux S 0 t σ ^ 2 ∂μ)) +
      (3 * (∫ σ, flux S 0 t σ ^ 2 ∂μ) ^ 2 - (∫ σ, flux S 0 t σ ^ 4 ∂μ)) / 6 := by
  have hl : Tendsto (fun Ω => XY.freeLaw β Ω) atTop (𝓝 (XY.freeState β)) :=
    XY.tendsto_freeLaw hβ (fun T => eventually_ge_atTop T)
  have hi {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
      Tendsto (fun Ω => ∫ σ, F σ ∂(XY.freeLaw β Ω).toMeasure) atTop
        (𝓝 (∫ σ, F σ ∂(XY.freeState β).toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F,hF⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp hl
  have hm (i) (n : ℕ) := hi ((continuous_flux S i t).pow n)
  refine le_of_tendsto_of_tendsto
    (hi ((continuous_flux A 1 t).mul (continuous_flux B 1 t)))
    ((((hm 1 2).sub (hm 0 2)).const_add _).add
      (((((hm 0 2).pow 2).const_mul _).sub (hm 0 4)).div_const _)) ?_
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop ({0} : Finset Site)]
    with Ω hΩ hx
  let _ : Nonempty ↥Ω := ⟨⟨0,hx (Finset.mem_singleton_self 0)⟩⟩
  exact estimate hΩ ha hb ha' hb' hr hβ hχ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
end
