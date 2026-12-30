module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Conserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
import Mathlib.Tactic.Linarith

/-! A real local field is determined by its action on the vacuum. At each
scale, the distant smooth local vectors determine all matrix elements by
commutation and symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial
open scoped Topology InnerProductSpace ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {g f : Germ R heat (Fin 3)}

variable (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (hc : Clock (time R) heat)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)

include hsym in
/-- Moving both heats off the field recovers the operator of positive width. -/
theorem field_pair {J : Type*} (Φ : Heated (time R) heat J) (h : J)
    {a : ℝ} (ha : 0 < a) (u v : H) :
    ⟪u,Φ.op h a a v⟫_ℂ =
      ⟪heat a u,Φ.field hc h ⟨heat a v,hc.regular _ ha v⟩⟫_ℂ := by
  have h₁ := (hc.strong u).inner (𝕜 := ℂ)
    (((Φ.op h a a).continuous.tendsto _).comp (hc.strong v))
  have h₂ := (tendsto_const_nhds (x := heat a u)).inner (𝕜 := ℂ)
    (Φ.field_tendsto hc h ⟨heat a v,hc.regular _ ha v⟩)
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he : heat s * Φ.op h a a * heat s = heat a * Φ.op h s s * heat a := by
    rw [Φ.left h ha ha hs'.le,Φ.right h (add_pos hs' ha) ha hs'.le,Φ.left h hs' hs' ha.le,
      Φ.right h (add_pos ha hs') hs' ha.le,add_comm s a]
  change ⟪heat s u,Φ.op h a a (heat s v)⟫_ℂ = ⟪heat a u,Φ.op h s s (heat a v)⟫_ℂ
  rw [hsym s hs',hsym a ha]
  exact congrArg (inner ℂ u) (DFunLike.congr_fun he v)

/-- Test functions supported in a fixed box about the origin. -/
def Inside (h : Fin 3 → Radial.Test) : Prop :=
  ∀ k p, (h k).toFun p ≠ 0 → |p.1| ≤ 1 ∧ ‖p.2‖ ≤ 1

variable (hΩ : ∀ p, R p Ω = Ω) (hO : Regions R net Ω A B)
    (h : Fin 3 → Radial.Test) (hin : Inside h)
    (he : ∀ k a, 0 < a → g.op k a a Ω = f.op k a a Ω)

private theorem field_vacuum (hv : Ω ∈ orbit (time R))
    (hΩ : ∀ p, R p Ω = Ω) (he : ∀ k a, 0 < a → g.op k a a Ω = f.op k a a Ω) :
    (g.heated hR hT).field hc h ⟨Ω,hv⟩ = (f.heated hR hT).field hc h ⟨Ω,hv⟩ := by
  refine tendsto_nhds_unique_of_eventuallyEq ((g.heated hR hT).field_tendsto hc h ⟨Ω,hv⟩)
    ((f.heated hR hT).field_tendsto hc h ⟨Ω,hv⟩) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change smeared hR (fun k => g.op k a a) h Ω = smeared hR (fun k => f.op k a a) h Ω
  rw [smeared_apply,smeared_apply]
  simp only [slice,hΩ,fun k => he k a ha]

include hsym hΩ hO hin he in
theorem field_equal (hg : g.Local net) (hr : g.Real) (hf : f.Local net) (ht : f.Real)
    (v : orbit (time R)) :
    (g.heated hR hT).field hc h v = (f.heated hR hT).field hc h v := by
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hv := fixed_orbit (U := time R) (Ω := Ω) (fun t => hΩ (t,0))
  apply (hO.outer_dense 8 h₈).eq_of_inner_right ℂ
  rintro _ ⟨Y,hY,rfl⟩
  have ha : Away R net 8 h Y := by
    intro k p hp
    obtain ⟨ht,hs⟩ := hin k p hp
    exact hO.outer 8 h₈ p (by linarith only [ht]) (by linarith only [hs])
      Y (hR.time_group.mem_of_smooth hY)
  let z : orbit (time R) := ⟨Ω,hv⟩
  let w : orbit (time R) := ⟨Y Ω,smooth_orbit hY hv⟩
  have h₁ (m : Germ R heat (Fin 3)) (hm : m.Local net) (hm' : m.Real) :
      ⟪w.val,(m.heated hR hT).field hc h v⟫_ℂ = ⟪Y ((m.heated hR hT).field hc h z),v.val⟫_ℂ := by
    rw [(m.heated hR hT).field_symmetric hc h (heated_real m hR hT hm' h)]
    exact congrArg (fun u => ⟪u,v.val⟫_ℂ) (field_away m hR hT hc hm hm' hsym h₈ ha
      (fun _ hu => smooth_orbit hY hu) (fun _ hu => smooth_orbit (star_mem hY) hu) z)
  have hvac : (g.heated hR hT).field hc h z = (f.heated hR hT).field hc h z :=
    field_vacuum hR hT hc h hv hΩ he
  exact (h₁ g hg hr).trans (by rw [hvac]; exact (h₁ f hf ht).symm)

include hc hsym hΩ hO hin he hT in
theorem smeared_equal (hg : g.Local net) (hr : g.Real) (hf : f.Local net) (ht : f.Real)
    {a : ℝ} (ha : 0 < a) :
    smeared hR (fun k => g.op k a a) h = smeared hR (fun k => f.op k a a) h := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  change ⟪u,(g.heated hR hT).op h a a v⟫_ℂ = ⟪u,(f.heated hR hT).op h a a v⟫_ℂ
  rw [field_pair hc hsym _ _ ha,field_pair hc hsym _ _ ha,field_equal hR hT hc hsym hΩ hO h hin he hg hr hf ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance
end
