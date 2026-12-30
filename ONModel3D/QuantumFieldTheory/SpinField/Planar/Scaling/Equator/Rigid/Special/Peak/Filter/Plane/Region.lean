module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Product
import Mathlib.Tactic.NormNum

/-! Transport locality on both sides of the disk by shrinking the inner
commuting region as the outer region expands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

variable [CompleteSpace H] {G : Ground H}

private theorem moved_mem {M : VonNeumannAlgebra H} (W : Motion H) (h : A ∈ M) :
    W.conjStarAlgEquiv A ∈ conjugate W M := by
  rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
  exact h

theorem Placed.mono (h : Placed G V r A) (hb : r ≤ b) : Placed G V b A := by
  have hm : G.net.alg (near r) ≤ G.net.alg (near b) :=
    G.net.mono fun _ hx => lt_of_lt_of_le hx hb
  exact ⟨hm h.direct,hm h.inverse⟩

namespace Region

variable (h : Region G U V l)
include h

theorem placed (hA : Joint G U V l r A) : Placed G V r A :=
  ⟨h.group.mem_of_smooth hA.direct,h.group.mem_of_smooth hA.inverse⟩

theorem flipped (hA : Placed G V r A) : Placed G V r (V.conjStarAlgEquiv A) := by
  refine ⟨hA.inverse,?_⟩
  change (V * V).conjStarAlgEquiv A ∈ _
  rw [h.square]
  exact hA.direct

theorem exterior (hr : 0 < r) :
    V.conjStarAlgEquiv A ∈ G.net.alg (near r) ↔ A ∈ (G.net.alg (near r⁻¹)).commutant := by
  rw [← h.out r hr,mem_conjugate]
  change _ ↔ (V⁻¹).conjStarAlgEquiv A ∈ _
  rw [h.toRelations.inverted]

theorem translated (hr : 0 < r) (hb : 0 < b) (h₁ : r+|t| ≤ b)
    (h₂ : b⁻¹+|t| ≤ r⁻¹) (hA : Placed G V r A) :
    Placed G V b (moved U A t) := by
  refine ⟨h.move h₁ (moved_mem _ hA.direct),(h.exterior hb).mpr ?_⟩
  have hin := (h.exterior hr).mp hA.inverse
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => ?_
  have hy : moved U Y (-t) ∈ G.net.alg (near r⁻¹) :=
    h.move (by rwa [abs_neg] : b⁻¹+|-t| ≤ r⁻¹) (moved_mem _ hY)
  have he := congrArg (U t).conjStarAlgEquiv (VonNeumannAlgebra.mem_commutant_iff.mp hin _ hy)
  rw [map_mul,map_mul] at he
  have hw : (U t).conjStarAlgEquiv (moved U Y (-t)) = Y := by
    change moved U (moved U Y (-t)) t = _
    rw [← h.group.moved_add,add_neg_cancel,h.group.moved_zero]
  rw [hw] at he
  exact he

theorem small_time (hr : 0 < r) (hb : r < b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ A, Placed G V r A → Placed G V b (moved U A t) := by
  have h₀ (c : ℝ) : Tendsto (fun t : ℝ => c+|t|) (𝓝 0) (𝓝 c) := by
    have hf : Continuous fun t : ℝ => c+|t| := continuous_const.add continuous_id.abs
    simpa only [abs_zero,add_zero] using hf.tendsto 0
  filter_upwards [(h₀ r).eventually_le_const hb,
    (h₀ b⁻¹).eventually_le_const (inv_lt_inv₀ (hr.trans hb) hr |>.mpr hb)] with t ht ht' A hA
  exact h.translated hr (hr.trans hb) ht ht' hA

theorem small_opposite (hr : 0 < r) (hb : r < b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ A, Placed G V r A → Placed G V b (moved (opposite U V) A t) := by
  filter_upwards [h.small_time hr hb] with t ht A hA
  exact h.flipped (ht _ (h.flipped hA))

theorem small_scale (hr : 0 < r) (hb : r < b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ A, Placed G V r A → Placed G V b (moved l A t) := by
  have h₀ : Tendsto (fun t : ℝ => exp t*r) (𝓝 0) (𝓝 r) := by
    simpa only [Real.exp_zero,one_mul] using (Real.continuous_exp.tendsto 0).mul_const r
  have h₁ : Tendsto (fun t : ℝ => exp (-t)*r) (𝓝 0) (𝓝 r) :=
    h₀.comp (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ))
  filter_upwards [h₀.eventually_le_const hb,h₁.eventually_le_const hb] with t ht ht' A hA
  have step (q : ℝ) (hq : exp q*r ≤ b) (B : H →L[ℂ] H) (hB : B ∈ G.net.alg (near r)) :
      (l q).conjStarAlgEquiv B ∈ G.net.alg (near b) := by
    have hf := moved_mem (l q) hB
    rw [h.scale q r hr] at hf
    exact G.net.mono (fun _ hx => lt_of_lt_of_le hx hq) hf
  refine ⟨step t ht A hA.direct,?_⟩
  change (V * l t).conjStarAlgEquiv A ∈ _
  rw [h.flip]
  exact step (-t) ht' _ hA.inverse

theorem small_chart (hr : 0 < r) (hb : r < b) :
    ∀ᶠ g : Parameter in 𝓝 0, ∀ A, Placed G V r A → Placed G V b (sweep U V l A g) := by
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  obtain ⟨d,hd,hdb⟩ := exists_between hcb
  have h₁ : Tendsto (fun g : Parameter => g.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun g : Parameter => g.2.1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have h₃ : Tendsto (fun g : Parameter => g.2.2) (𝓝 0) (𝓝 0) :=
    (continuous_snd.comp continuous_snd).tendsto _
  filter_upwards [h₁.eventually (h.small_time (hr.trans (hc.trans hd)) hdb),
    h₂.eventually (h.small_scale (hr.trans hc) hd),
    h₃.eventually (h.small_opposite hr hc)] with g h₁ h₂ h₃ A hA
  exact h₁ _ (h₂ _ (h₃ _ hA))

theorem joint (hA : Placed G V r A) (hr : 0 < r) (hb : r < b)
    (hs : ContDiffAt ℝ ∞ (sweep U V l A) 0) : Joint G U V l b A := by
  have hm := (h.small_time hr hb).mono fun t ht => ht A hA
  have hf := (h.small_time hr hb).mono fun t ht => ht _ (h.flipped hA)
  exact ⟨⟨h.toRelations.direct hs,hm.mono fun _ h => h.direct⟩,
    ⟨h.toRelations.inverse hs,hf.mono fun _ h => h.direct⟩,hs⟩

end Region

theorem Joint.move (hA : Joint G U V l 4 A) (h : Region G U V l) :
    ∀ᶠ t : ℝ in 𝓝 0, Joint G U V l 8 (moved U A t) := by
  filter_upwards [h.small_time (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) < 6)]
    with t ht
  exact h.joint (ht _ (h.placed hA)) (by norm_num) (by norm_num) (h.toRelations.shifted hA.chart t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
