module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Interpolation
import Mathlib.Tactic.Positivity

/-! Uniform continuation of the lattice error along one or two coordinate windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter Metric
open scoped Topology

/-- A compact target and a real row of samples in one coordinate. -/
structure Row where
  origin : ℝ
  width : ℝ
  pos : 0 < width
  domain : Set ℂ
  open_domain : IsOpen domain
  connected : IsPreconnected domain
  line : ∀ x : ℝ, 0 < x → x ≤ width → ((origin : ℂ) + (x : ℂ)) ∈ domain
  target : Set ℂ
  compact : IsCompact target
  inside : target ⊆ domain

namespace Row

variable (X Y : Row) {δ : ℝ}

/-- Positive integer samples starting just after the origin. -/
def sample (N : ℝ) (z : ℂ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ (j:ℝ) ≤ X.width * N ∧ z = (X.origin:ℂ) + (((j:ℝ)*N⁻¹:ℝ):ℂ)

theorem sample_domain {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : X.sample N z) :
    z ∈ X.domain := by
  obtain ⟨j,hj,h,rfl⟩ := hz
  apply X.line _ (by positivity)
  rwa [← div_eq_mul_inv,div_le_iff₀ hN]

private theorem translated {D : Set ℂ} (a : ℂ) :
    (fun z => a+z) ⁻¹' D = (fun z => z-a) '' D := by
  ext z
  constructor
  · intro hz
    exact ⟨a+z,hz,add_sub_cancel_left a z⟩
  · rintro ⟨w,hw,rfl⟩
    exact show a + (w-a) ∈ D by rwa [add_comm,sub_add_cancel]

theorem fast (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℝ in atTop, ∀ f : ℂ → ℂ,
      Differentiable ℂ f → (∀ z ∈ X.domain, ‖f z‖ ≤ 2) →
      (∀ z, X.sample N z → ‖f z‖ ≤ Real.exp (-δ*N)) →
      ∀ z ∈ X.target, ‖f z‖ ≤ Real.exp (-γ*N) := by
  let P (N : ℝ) (f : ℂ → ℂ) :=
    Differentiable ℂ f ∧ (∀ z ∈ X.domain, ‖f z‖ ≤ 2) ∧
      ∀ z, X.sample N z → ‖f z‖ ≤ Real.exp (-δ*N)
  let ι := {p : ℝ × (ℂ → ℂ) // P p.1 p.2}
  let r : ι → ℝ := fun i => i.val.1
  let V := comap r atTop
  let F : ι → ℂ → ℂ := fun i z => i.val.2 ((X.origin : ℂ)+z)
  let U := (fun z => (X.origin:ℂ)+z) ⁻¹' X.domain
  let K := (fun z => (X.origin:ℂ)+z) ⁻¹' X.target
  have hr : Tendsto r V atTop := tendsto_comap
  have ho : IsOpen U := X.open_domain.preimage (continuous_const.add continuous_id)
  have hc : IsPreconnected U := by
    rw [show U = _ from translated (D := X.domain) X.origin]
    exact X.connected.image _ (continuous_id.sub continuous_const).continuousOn
  have hk : IsCompact K := by
    rw [show K = _ from translated (D := X.target) X.origin]
    exact X.compact.image (continuous_id.sub continuous_const)
  have hgrid : Crossing.Grid V r F X.width := by
    refine ⟨δ,hδ,.of_forall fun i j hj hl => ?_⟩
    exact i.property.2.2 _ ⟨j,hj,hl,rfl⟩
  have hslow : Crossing.Slow V r F U := by
    intro ε hε
    filter_upwards [(Real.tendsto_exp_atTop.comp
      (hr.const_mul_atTop hε)).eventually_ge_atTop 2] with i hi z hz
    exact (i.property.2.1 _ hz).trans hi
  have hd : ∀ᶠ i in V, DifferentiableOn ℂ (F i) U :=
    .of_forall fun i =>
      (i.property.1.comp ((differentiable_const _).add differentiable_id)).differentiableOn
  have hmid : ((X.width/2:ℝ):ℂ) ∈ U :=
    X.line _ (half_pos X.pos) (half_lt_self X.pos).le
  obtain ⟨γ,hγ,he⟩ := hgrid.fast hr ho hc hslow hd (half_pos X.pos) (half_lt_self X.pos)
    hmid hk (show K ⊆ U from preimage_mono X.inside)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_comap.mp he] with N hN f hf hb hs z hz
  have hz' : z-(X.origin:ℂ) ∈ K := by
    show (X.origin:ℂ)+(z-(X.origin:ℂ)) ∈ X.target
    rwa [add_comm,sub_add_cancel]
  have h := hN (⟨(N,f),hf,hb,hs⟩ : ι) rfl _ hz'
  change ‖f ((X.origin:ℂ)+(z-(X.origin:ℂ)))‖ ≤ _ at h
  rwa [add_comm (X.origin:ℂ),sub_add_cancel] at h

theorem pair (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℝ in atTop, ∀ f : ℂ → ℂ → ℂ,
      (∀ w, Differentiable ℂ (fun z => f z w)) → (∀ z, Differentiable ℂ (f z)) →
      (∀ z ∈ X.domain, ∀ w ∈ Y.domain, ‖f z w‖ ≤ 2) →
      (∀ z, X.sample N z → ∀ w, Y.sample N w → ‖f z w‖ ≤ Real.exp (-δ*N)) →
      ∀ z ∈ X.target, ∀ w ∈ Y.target, ‖f z w‖ ≤ Real.exp (-γ*N) := by
  obtain ⟨β,hβ,hx⟩ := X.fast hδ
  obtain ⟨γ,hγ,hy⟩ := Y.fast hβ
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hx,hy,eventually_gt_atTop 0] with N hX hY hN f hd he hb hs z hz
  apply hY (f z) (he z) (hb z (X.inside hz))
  intro w hw
  exact hX _ (hd w) (fun u hu => hb u hu w (Y.sample_domain hN hw))
    (fun u hu => hs u hu w hw) z hz

end Row

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
