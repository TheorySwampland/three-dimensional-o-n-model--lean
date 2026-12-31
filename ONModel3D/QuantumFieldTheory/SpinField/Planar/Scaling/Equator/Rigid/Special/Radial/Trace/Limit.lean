module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Diagonal

/-! Removing the heat on both sides of a point field yields a
bounded continuous function for each pair of smooth vectors. The
limit is uniform over all real translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open scoped BoundedContinuousFunction

variable (g : Germ R p κ) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H}

private def family : Submodule ℝ (ℝ → (ℝ × ℂ) →ᵇ ℂ) :=
  Submodule.span ℝ {F | ∃ k, ∃ z ∈ orbit (time R), ∃ v ∈ orbit (time R), F = row g hR z v k}

private theorem mem_family (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (k : κ) :
    row g hR z v k ∈ family g hR :=
  Submodule.subset_span ⟨k,z,hz,v,hv,rfl⟩

include hR hT hc hsym in
private theorem closed : Closed (family g hR : Set (ℝ → (ℝ × ℂ) →ᵇ ℂ)) := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k,z,hz,v,hv,rfl⟩ := hF
    exact ⟨-row g hR z (energy (time R) v) k + -row g hR (energy (time R) z) v k,
      add_mem (neg_mem (mem_family g hR hz (hc.stable v hv) k))
        (neg_mem (mem_family g hR (hc.stable z hz) hv k)),
      fun s hs => diagonal g hR hT hc hsym hz hv k hs.1⟩
  | zero => exact ⟨0,zero_mem _,fun s _ => hasDerivAt_const s 0⟩
  | add F G _ _ hF hG =>
    obtain ⟨dF,h₁,hF⟩ := hF
    obtain ⟨dG,h₂,hG⟩ := hG
    exact ⟨dF + dG,add_mem h₁ h₂,fun s hs => (hF s hs).add (hG s hs)⟩
  | smul c F _ hF =>
    obtain ⟨dF,h₁,hF⟩ := hF
    exact ⟨c • dF,Submodule.smul_mem _ c h₁,fun s hs => (hF s hs).const_smul c⟩

private theorem tame : Tame (family g hR : Set (ℝ → (ℝ × ℂ) →ᵇ ℂ)) g.order := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k,z,_,v,_,rfl⟩ := hF
    obtain ⟨C,hC,hb⟩ := g.bound k
    refine ⟨C * ‖z‖ * ‖v‖,by positivity,fun s hs => ?_⟩
    refine (table_bound hR (g.op k s s) z v).trans ?_
    rw [mul_right_comm (C * ‖z‖),mul_right_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _)) (norm_nonneg _)
  | zero => exact ⟨0,le_rfl,fun s _ => by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨C,hC,hF⟩ := hF
    obtain ⟨D,hD,hG⟩ := hG
    refine ⟨C+D,add_nonneg hC hD,fun s hs => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hF s hs) (hG s hs))
  | smul c F _ hF =>
    obtain ⟨C,hC,hF⟩ := hF
    refine ⟨‖c‖ * C,by positivity,fun s hs => ?_⟩
    rw [mul_assoc]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hF s hs) (norm_nonneg c))

include hR hT hc hsym

theorem limit (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (k : κ) :
    ∃ f : (ℝ × ℂ) →ᵇ ℂ, Tendsto (row g hR z v k) (𝓝[>] 0) (𝓝 f) ∧
      boundary g z v k = (f : ℝ × ℂ → ℂ) := by
  obtain ⟨f,hf⟩ := boundary_limit (closed g hR hT hc hsym) g.order (tame g hR)
    (mem_family g hR hz hv k)
  refine ⟨f,hf,funext fun x => ?_⟩
  exact ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf).tendsto_at x).limUnder_eq

theorem uniform (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (k : κ) :
    TendstoUniformly (matrix g z v k) (boundary g z v k) (𝓝[>] 0) := by
  obtain ⟨f,hf,he⟩ := limit g hR hT hc hsym hz hv k
  rw [he]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf

theorem continuous_boundary (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (k : κ) :
    Continuous (boundary g z v k) := by
  obtain ⟨f,_,he⟩ := limit g hR hT hc hsym hz hv k
  rw [he]
  exact f.continuous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
