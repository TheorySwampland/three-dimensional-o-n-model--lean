module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Same
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

/-! Uniform positivity on the two marked windows along the selected outward
filter. The common cluster of the two ordered pair readings controls the
opposite orientations, and the equal orientations only cost a bounded term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Filter Collision QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ B : ℝ} {q : Cycle} {d : ℕ} {W : Peak.Windows}

theorem lower_at {Γ : Ring.Gauge} (hs : Peak.StrongAt W Γ (unitReading μ d) B d) (h : SelectedAt ν S z μ Γ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    ∀ᶠ R in q.far, ∀ x ∈ W.first.region, ∀ y ∈ W.second.region,
      1 ≤ responseAt q.main ν z Γ R d x y := by
  classical
  let U := q.outward.val.map (fun n : ℕ => (2:ℝ)^n)
  let good (R : ℝ) := ∀ x ∈ W.first.region, ∀ y ∈ W.second.region,
    1 ≤ responseAt q.main ν z Γ R d x y
  change ∀ᶠ R in (U : Filter ℝ), good R
  by_contra hbad
  have hb := Ultrafilter.eventually_not.mpr hbad
  have pick (R : ℝ) : ∃ x ∈ W.first.region, ∃ y ∈ W.second.region,
      ¬ good R → responseAt q.main ν z Γ R d x y < 1 := by
    by_cases hg : good R
    · have h₀ : 0 ≤ 2*W.r := mul_nonneg zero_le_two W.pos.le
      exact ⟨W.f,Metric.mem_closedBall_self h₀,W.g,Metric.mem_closedBall_self h₀,
        fun hn => (hn hg).elim⟩
    unfold good at hg
    push Not at hg
    obtain ⟨x,hx,y,hy,ht⟩ := hg
    exact ⟨x,hx,y,hy,fun _ => ht⟩
  choose x hx y hy ht using pick
  have hr : Tendsto (fun a : ℝ => a) (U : Filter ℝ) q.far := tendsto_id
  have sx (a) := W.slab (x := x a) (Or.inl (hx a))
  have sy (a) := W.slab (x := y a) (Or.inr (hy a))
  have hne (a) := W.ne (hx a) (hy a)
  have hh (a) : 0 < Γ.kernel (x a) (y a) :=
    Ring.Control.kernel_pos Γ (hne a)
  have h₀ := mul_pos (by norm_num : (0:ℝ) < 4) W.pos
  let G := fun a => Γ.kernel (x a) (y a)
  have hm : Set.Icc 0 (Γ.radial (4*W.r)) ∈ U.map G := by
    refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun a => ⟨(hh a).le,?_⟩)
    have he := W.apart _ (hx a) _ (hy a)
    rw [dist_eq_norm] at he
    exact h.control.decrease h₀ (he.trans (norm_le_radius _))
  obtain ⟨p,hp,hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hxy : Tendsto G (U : Filter ℝ) (𝓝 p) := hlim
  have hyx : Tendsto (fun a => Γ.kernel (y a) (x a)) (U : Filter ℝ) (𝓝 p) :=
    hxy.congr fun a => by
      rw [show G a = Γ.kernel (x a) (y a) from rfl, ← h.toSampleAt.joint_pair (hne a),
        ← h.toSampleAt.joint_pair (hne a).symm]
      exact joint_comm_on q.main h.toSeparatedBound (by simp [(hne a).symm])
  obtain ⟨A,K,hK,ha,ha',hk'⟩ := mark_limit_at h hd hk hr
    (Eventually.of_forall fun a => (sx a).2.2)
    (Eventually.of_forall fun a => ⟨(sy a).1,(sy a).2.1,hne a⟩)
    (Eventually.of_forall fun a => hs.bound _ (Or.inr (hy a))) hxy
  obtain ⟨D,L,hL,hf,hf',hl'⟩ := mark_limit_at h hd hk hr
    (Eventually.of_forall fun a => (sy a).2.2)
    (Eventually.of_forall fun a => ⟨(sx a).1,(sx a).2.1,(hne a).symm⟩)
    (Eventually.of_forall fun a => hs.bound _ (Or.inl (hx a))) hyx
  have hp' := ge_of_tendsto (((hxy.const_mul (unitReading μ d)).const_mul (8 / (d:ℝ))).sub_const
    (8*((d:ℝ)*unitReading μ d*B)^2)) (Eventually.of_forall fun a => hs.price _ (hx a) _ (hy a))
  have he := Top.opposite_lower (show 0 < d by omega) hK hL ha' hf' hk' hl'
    (mul_nonneg (hd.positive d le_rfl).le hp.1)
  have ho := Peak.opposite_limit ha hf
  have ht' := ho.eventually_const_le
    (show 2 + 2*unitReading μ d*Peak.expense d B < Top.opposite A D by linarith only [hp',he])
  obtain ⟨a,hb',ha₀,ha₁⟩ := (hb.and (ht'.and (same_bound_at h hd hk hs hr
    (Eventually.of_forall hx) (Eventually.of_forall hy)))).exists
  have hn := ht a hb'
  unfold responseAt at hn
  linarith only [ha₀,ha₁,hn]

theorem lower (hs : Peak.Strong W Δ (unitReading μ d) B d) (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    ∀ᶠ R in q.far, ∀ x ∈ W.first.region, ∀ y ∈ W.second.region,
      1 ≤ response q.main ν z Δ R d x y := by
  simpa only [response_power] using lower_at hs.general h.general hd hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
