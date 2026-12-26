module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Same
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The two opposite orientations retain a strictly positive singular
contribution. The two equal orientations cost only a bounded amount.
This lower bound holds throughout two disjoint closed windows, without
requiring a choice of a common limit for all moving marked moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos factor_antitone)
open Pole (tip)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ B : ℝ} {b : ℕ → ℝ} {d : ℕ} {W : Windows}

theorem Windows.slab (W : Windows) {x : Point 2}
    (hx : x ∈ W.first.region ∪ W.second.region) : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2 := by
  have he := W.safe x hx
  exact ⟨by linarith only [he.1,W.pos],by linarith only [he.2.1,W.pos],he.2.2⟩

theorem Windows.ne (W : Windows) {x y : Point 2} (hx : x ∈ W.first.region)
    (hy : y ∈ W.second.region) : x ≠ y :=
  dist_pos.mp ((mul_pos (by norm_num) W.pos).trans_le (W.apart _ hx _ hy))

private theorem opposite_limit {ι : Type*} {L : Filter ι}
    {F G : ι → ℕ → ℝ} {A B : ℕ → ℝ}
    (hf : ∀ i, Tendsto (fun a => F a i) L (𝓝 (A i)))
    (hg : ∀ i, Tendsto (fun a => G a i) L (𝓝 (B i))) :
    Tendsto (fun a => Top.opposite (F a) (G a)) L (𝓝 (Top.opposite A B)) := by
  exact (((((hf 1).mul (hg 1)).add ((hg 1).mul (hf 1))).const_mul 2).sub
    (((hf 0).mul (hg 2)).add ((hg 0).mul (hf 2)))).sub
    (((hf 2).mul (hg 0)).add ((hg 2).mul (hf 0)))

theorem Strong.lower (hs : Strong W Δ (b d) B d) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)
    (hd : Terminal.Degree b d) (hk : 2 ≤ d) :
    ∀ᶠ R in atTop, ∀ x ∈ W.first.region, ∀ y ∈ W.second.region,
      1 ≤ response ν z Δ R d x y := by
  rw [eventually_atTop]
  by_contra! bad
  choose R hR x hx y hy ht using bad
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have hr : Tendsto R (U : Filter ℝ) atTop :=
    (tendsto_atTop_mono hR tendsto_id).mono_left (Ultrafilter.of_le _)
  have sx (a) := W.slab (x := x a) (Or.inl (hx a))
  have sy (a) := W.slab (x := y a) (Or.inr (hy a))
  have hne (a) := W.ne (hx a) (hy a)
  have hh (a) : 0 < powerKernel Δ (x a) (y a) :=
    factor_pos Δ (radius_pos (sub_ne_zero.mpr (hne a)))
  have h₀ := mul_pos (by norm_num : (0:ℝ) < 4) W.pos
  let G := fun a => powerKernel Δ (x a) (y a)
  have hm : Set.Icc 0 (factor Δ (4*W.r)) ∈ U.map G := by
    refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun a => ⟨(hh a).le,?_⟩)
    have he := W.apart _ (hx a) _ (hy a)
    rw [dist_eq_norm] at he
    exact factor_antitone (by linarith only [h.lower] : 0 < Δ) h₀ (he.trans (norm_le_radius _))
  obtain ⟨p,hp,hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hxy : Tendsto G (U : Filter ℝ) (𝓝 p) := hlim
  have hyx : Tendsto (fun a => powerKernel Δ (y a) (x a)) (U : Filter ℝ) (𝓝 p) :=
    hxy.congr fun a => by
      rw [show G a = powerKernel Δ (x a) (y a) from rfl, ← Cloud.joint_pair h hg hu (hne a),
        ← Cloud.joint_pair h hg hu (hne a).symm]
      exact Cloud.joint_comm h.toRegular hg (by simp [(hne a).symm])
  obtain ⟨A,K,hK,ha,ha',hk'⟩ := mark_limit h hg hu hb hd hk hr
    (Eventually.of_forall fun a => (sx a).2.2)
    (Eventually.of_forall fun a => ⟨(sy a).1,(sy a).2.1,hne a⟩)
    (Eventually.of_forall fun a => hs.bound _ (Or.inr (hy a))) hxy
  obtain ⟨D,L,hL,hf,hf',hl'⟩ := mark_limit h hg hu hb hd hk hr
    (Eventually.of_forall fun a => (sy a).2.2)
    (Eventually.of_forall fun a => ⟨(sx a).1,(sx a).2.1,(hne a).symm⟩)
    (Eventually.of_forall fun a => hs.bound _ (Or.inl (hx a))) hyx
  have hp' := ge_of_tendsto (((hxy.const_mul (b d)).const_mul (8 / (d:ℝ))).sub_const
    (8*((d:ℝ)*b d*B)^2)) (Eventually.of_forall fun a => hs.price _ (hx a) _ (hy a))
  have he := Top.opposite_lower (show 0 < d by omega) hK hL ha' hf' hk' hl'
    (mul_nonneg (hd.positive d le_rfl).le hp.1)
  have ho := opposite_limit ha hf
  have ht' := ho.eventually_const_le
    (show 2 + 2*b d*expense d B < Top.opposite A D by linarith only [hp',he])
  obtain ⟨a,ha₀,ha₁⟩ := (ht'.and (same_bound h hg hu hb hd hk hs hr
    (Eventually.of_forall hx) (Eventually.of_forall hy))).exists
  have hn := ht a
  unfold response at hn
  linarith only [ha₀,ha₁,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
