module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Side
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! A positive scale maps each coordinate half plane to another such half
plane. The rescaled field therefore agrees with the original once the
unitary action has been identified on the vacuum. -/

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

variable {V : Motion H} {q : ℝ}

private theorem side_scale (hq : 0 < q) (i : Fin 4) (L : ℝ) :
    (fun z : ℂ => q • z) '' side i L = side i (q*L) := by
  have hm (z : ℂ) : q • z ∈ side i (q*L) ↔ z ∈ side i L := by
    fin_cases i <;> simp [side,← mul_neg,mul_lt_mul_iff_right₀ hq]
  refine Set.Subset.antisymm ?_ fun z hz => ⟨q⁻¹ • z,?_,smul_inv_smul₀ hq.ne' z⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hm z).mpr hz
  rw [← hm,smul_inv_smul₀ hq.ne']
  exact hz

theorem Maps.sided (hm : Maps net V q) (hq : 0 < q) (hn : Monotone net) :
    Maps (Radial.sided net) V q := by
  intro D hd X hX
  by_cases he : ∃ i L, 0 < L ∧ D = side i L
  · obtain ⟨i,L,hL,rfl⟩ := he
    rw [sided_eq _ i hL] at hX
    have h := hm _ hd X hX
    rw [side_scale hq] at h ⊢
    rw [sided_eq _ _ (mul_pos hq hL)]
    exact h
  rw [Radial.sided,ite_eq_right he] at hX
  have h := hm ∅ isOpen_empty X hX
  rw [Set.image_empty] at h
  rw [Radial.sided]
  split
  · exact hn (Set.empty_subset _) h
  exact h

include hR hT hc hsym in
theorem extend (hΩ : ∀ p, R p Ω = Ω) (hO : Regions R (sided net) Ω A B)
    (hn : Monotone net) (hg : g.Local (sided net)) (hr : g.Real) (hb : Cubic g)
    (hq : 0 < q) (hv : HeatScale heat V q) (hm : Maps net V q) (hf : V Ω = Ω)
    (he : ∀ k a, 0 < a → V (g.op k a a Ω) = q^3 • g.op k (q*a) (q*a) Ω)
    (k : Fin 3) {a : ℝ} (ha : 0 < a) (v : H) :
    V (g.op k a a v) = q^3 • g.op k (q*a) (q*a) (V v) := by
  have hu (k : Fin 3) (a : ℝ) (ha : 0 < a) :
      g.op k a a Ω = (rescaled hb hq hv).op k a a Ω := by
    apply V.injective
    rw [rescaled_apply,hf,he k a ha]
  have hi := vacuum_unique hR hT hc hsym hΩ hO hu hg hr
    (rescaled_local hb hq hv (hm.sided hq hn) hg) (rescaled_real hb hq hv hr) k ha
  rw [hi,rescaled_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance
end
