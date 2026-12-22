module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! The four-point Fourier coefficient and the cosine comparison used in
`switch/window.md` (4). Both orientations of the new dipole are retained
in the lower bound, also when it shares a site with the background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {β : ℝ} {Λ : Finset Site}

theorem fourPoint_eq_moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (o z x y : ↥Λ) :
    fourPoint ν o.val z.val x.val y.val =
      (moment ν (evaluation o * evaluation z / (evaluation x * evaluation y))).re := by
  rw [fourPoint,← readings_charge_one,readings]
  apply integral_congr_ae
  filter_upwards with σ
  change XY.re _ =
    XY.re (point (σ o.val) * point (σ z.val) / (point (σ x.val) * point (σ y.val)) * 1)
  rw [mul_one]

theorem freeGraph_fourPoint (hβ : 0 ≤ β) (Λ : Finset Site) (o z x y : ↥Λ) :
    fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling
        (evaluation o * evaluation z / (evaluation x * evaluation y)) =
      fourPoint (freeLaw β Λ) o.val z.val x.val y.val := by
  rw [freeGraph_fourier,fourPoint_eq_moment _ o z x y]

theorem continuous_fourPoint (o z x y : Site) : Continuous fun ν => fourPoint ν o z x y := by
  let S : Finset Site := {o,z,x,y}
  let a : ↥S := ⟨o,by simp [S]⟩
  let b : ↥S := ⟨z,by simp [S]⟩
  let c : ↥S := ⟨x,by simp [S]⟩
  let d : ↥S := ⟨y,by simp [S]⟩
  exact (continuous_moment_re (evaluation a * evaluation b / (evaluation c * evaluation d))).congr
    fun ν => (fourPoint_eq_moment ν a b c d).symm

theorem tendsto_fourPoint (hβ : 0 ≤ β) {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) (o z x y : Site) :
    Tendsto (fun i => fourPoint (freeLaw β (Ω i)) o z x y) l
      (𝓝 (fourPoint (freeState β) o z x y)) :=
  ((continuous_fourPoint o z x y).tendsto _).comp (tendsto_freeLaw hβ hΩ)

theorem fourPoint_nonneg (hβ : 0 ≤ β) (o z x y : Site) :
    0 ≤ fourPoint (freeState β) o z x y := by
  refine ge_of_tendsto (tendsto_fourPoint hβ eventually_subset_box o z x y) ?_
  filter_upwards [eventually_subset_box {o,z,x,y}] with r hr
  exact (fourier_nonneg _ (freeGraph hβ (box r)).nonneg _).trans_eq
    (freeGraph_fourPoint hβ (box r) ⟨o,hr (by simp)⟩ ⟨z,hr (by simp)⟩
      ⟨x,hr (by simp)⟩ ⟨y,hr (by simp)⟩)

theorem freeLaw_fourPoint_add_lower (hβ : 0 ≤ β) (o z x y : ↥Λ) :
    freeResponse hβ Λ z.val x.val * freeResponse hβ Λ o.val y.val ≤
      (fourPoint (freeLaw β Λ) o.val z.val x.val y.val +
        fourPoint (freeLaw β Λ) o.val x.val z.val y.val) / 2 := by
  have h := Current.fourier_product_lower (freeGraph hβ Λ).charge (freeGraph hβ Λ).nonneg
    (evaluation o / evaluation y) (evaluation z / evaluation x)
  rw [Current.fourier_product,div_mul_div_comm,div_eq_mul_inv (evaluation o / evaluation y),
    inv_div,div_mul_div_comm,freeGraph_fourPoint,freeGraph_fourPoint,
    fourPoint_comm_right _ o.val z.val y.val x.val,fourPoint_comm_right _ o.val x.val y.val z.val,
    ← response_one,← response_one] at h
  rw [freeResponse,dite_eq_left ⟨z.property,x.property⟩,
    freeResponse,dite_eq_left ⟨o.property,y.property⟩]
  exact h

/-- The two four-point functions have opposite orientations of the `z,x` pair. -/
theorem fourPoint_add_lower (hβ : 0 ≤ β) (o z x y : Site) :
    spinTwoPoint (freeState β) (x-z) * spinTwoPoint (freeState β) (y-o) ≤
      (fourPoint (freeState β) o z x y + fourPoint (freeState β) o x z y) / 2 := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_freeResponse hβ eventually_subset_box z x).mul
      (tendsto_freeResponse hβ eventually_subset_box o y))
    (((tendsto_fourPoint hβ eventually_subset_box o z x y).add
      (tendsto_fourPoint hβ eventually_subset_box o x z y)).div_const 2) ?_
  filter_upwards [eventually_subset_box {o,z,x,y}] with r hr
  exact freeLaw_fourPoint_add_lower hβ (Λ := box r) ⟨o,hr (by simp)⟩ ⟨z,hr (by simp)⟩
    ⟨x,hr (by simp)⟩ ⟨y,hr (by simp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
