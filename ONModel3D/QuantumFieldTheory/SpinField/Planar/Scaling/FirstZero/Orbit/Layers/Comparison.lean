module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Product

/-! At each fixed outer radius the comparison is uniform over the
outer shell. Reduce the inner shell first, retaining both the chosen
tail and the common stage of the two legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Cloud (Stage atom)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open Lower (short shortAt zoneAt zone_time_at ref ref_sum double_product_at)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {Γ : Ring.Gauge} {q : Cycle} {c L : ℝ}

theorem compare_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c)
    {F : Stage → Dose → Dose → ℝ} {G : Stage → Dose → ℝ}
    {f : Point 2 → Point 2 → ℝ} {g : Point 2 → ℝ}
    (hF : ∀ a u v, F a u v =
      Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (hG : ∀ a u, G a u = Cloud.sum u (fun i => G a (atom i)))
    (hf : ∀ {x y : Point 2} {i j : Stage → Site},
      Tendsto (fun a => point a.2 (i a)) (stage q.main : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage q.main : Filter Stage) (𝓝 y) →
      0 < x 0 → x 0 < c → 0 < y 0 → y 0 < x 0 →
      Tendsto (fun a => F a (atom (i a)) (atom (j a)) / Γ.kernel 0 (point a.2 (i a)) /
        Γ.kernel 0 (point a.2 (j a))) (stage q.main : Filter Stage) (𝓝 (f x y)))
    (hg' : ∀ {x : Point 2} {i : Stage → Site},
      Tendsto (fun a => point a.2 (i a)) (stage q.main : Filter Stage) (𝓝 x) →
      0 < x 0 → x 0 < c →
      Tendsto (fun a => G a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)))
        (stage q.main : Filter Stage) (𝓝 (g x)))
    (hm : ∀ {K : ℝ}, 0 < K → ∀ {x : Point 2}, 0 < x 0 → x 0 < c →
      Tendsto (fun p : Point 2 × Point 2 => f p.2 p.1 - g p.2 * Leg.legAt q.main ν z Γ Pole.tip p.1)
        (Leg.approach Γ K ×ˢ 𝓝 x) (𝓝 0))
    (hl : Tendsto (fun p => G p.2 (shortAt Γ p.1 p.2)) q.phase (𝓝 L)) :
    Tendsto (fun p => F p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 (L * q.slopeAt ν z Γ)) := by
  obtain ⟨K,hK,hc⟩ := covers h
  have ht := (hl.comp (outer_stage q)).mul ((ref_limit_at h).comp q.inner_limit)
  suffices hd : Tendsto (fun p : ℝ × ℝ × Stage =>
      F p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2) -
        G p.2.2 (shortAt Γ p.1 p.2.2) * ref ν z p.2.2 (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 0) by
    have hsum := hd.add ht
    rw [zero_add] at hsum
    exact hsum.congr fun _ => sub_add_cancel _ _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [Cycle.double,eventually_curry_iff]
  filter_upwards [q.radial_pos,q.radial_zero.eventually_lt_const (half_pos hp)] with s hs hs'
  change s < c/2 at hs'
  have hout (x) (hx : x ∈ (zoneAt Γ s).region) : 0 < x 0 ∧ x 0 < c := by
    have hxt := zone_time_at hs hx
    constructor <;> linarith only [hxt,hs,hs']
  have he := zone_uniform_at hc (s := s)
    (f := fun x y => f x y - g x * Leg.legAt q.main ν z Γ Pole.tip y)
    (fun x hx => hm hK (hout x hx).1 (hout x hx).2) (half_pos hε)
  rw [Cycle.phase,eventually_curry_iff]
  filter_upwards [q.radial_pos,he,q.radial_zero.eventually_lt_const (half_pos hs),
    q.radial_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with r hr hxy hr' hr''
  change r < s/2 at hr'
  change r < 1/2 at hr''
  let D := fun (a : Stage) (i j : Site) =>
    F a (atom i) (atom j) / Γ.kernel 0 (point a.2 i) / Γ.kernel 0 (point a.2 j) -
      G a (atom i) / Γ.kernel 0 (point a.2 i) *
        (ref ν z a (atom j) / Γ.kernel 0 (point a.2 j))
  have hd : ∀ x ∈ (zoneAt Γ s).region, ∀ y ∈ (zoneAt Γ r).region, ∀ i j : Stage → Site,
      Tendsto (fun a => point a.2 (i a)) (stage q.main : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage q.main : Filter Stage) (𝓝 y) →
      ∀ᶠ a in (stage q.main : Filter Stage), |D a (i a) (j a)| ≤ ε/2 := by
    intro x hx y hy i j hi hj
    obtain ⟨hx₀,hxc⟩ := hout x hx
    have hxt := zone_time_at hs hx
    have hyt := zone_time_at hr hy
    have hy₀ : 0 < y 0 := by linarith only [hyt.1,hr]
    have hy₁ : y 0 < 1 := by linarith only [hyt.2,hr'']
    have hyx : y 0 < x 0 := by linarith only [hyt.2,hxt.1,hr',hs]
    exact ((hf hi hj hx₀ hxc hy₀ hyx).sub ((hg' hi hx₀ hxc).mul
      (ref_atom_at h.toSampleAt hj hy₀ hy₁))).abs.eventually_le_const (hxy x hx y hy)
  filter_upwards [double_avg_le_at q.main (Γ := Γ) (F := D) hs hr hd] with a ha
  simp only [Real.dist_eq,sub_zero]
  rw [hF,hG,ref_sum,double_product_at]
  exact ha.trans_lt (half_lt_self hε)

theorem compare (h : Selected ν S z μ Δ q) (hp : 0 < c)
    {F : Stage → Dose → Dose → ℝ} {G : Stage → Dose → ℝ}
    {f : Point 2 → Point 2 → ℝ} {g : Point 2 → ℝ}
    (hF : ∀ a u v, F a u v =
      Cloud.sum u (fun i => Cloud.sum v (fun j => F a (atom i) (atom j))))
    (hG : ∀ a u, G a u = Cloud.sum u (fun i => G a (atom i)))
    (hf : ∀ {x y : Point 2} {i j : Stage → Site},
      Tendsto (fun a => point a.2 (i a)) (stage q.main : Filter Stage) (𝓝 x) →
      Tendsto (fun a => point a.2 (j a)) (stage q.main : Filter Stage) (𝓝 y) →
      0 < x 0 → x 0 < c → 0 < y 0 → y 0 < x 0 →
      Tendsto (fun a => F a (atom (i a)) (atom (j a)) / powerKernel Δ 0 (point a.2 (i a)) /
        powerKernel Δ 0 (point a.2 (j a))) (stage q.main : Filter Stage) (𝓝 (f x y)))
    (hg' : ∀ {x : Point 2} {i : Stage → Site},
      Tendsto (fun a => point a.2 (i a)) (stage q.main : Filter Stage) (𝓝 x) →
      0 < x 0 → x 0 < c →
      Tendsto (fun a => G a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
        (stage q.main : Filter Stage) (𝓝 (g x)))
    (hm : ∀ {x : Point 2}, 0 < x 0 → x 0 < c →
      Tendsto (fun p : Point 2 × Point 2 => f p.2 p.1 - g p.2 * Leg.leg q.main ν z Δ Pole.tip p.1)
        ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0))
    (hl : Tendsto (fun p => G p.2 (short Δ p.1 p.2)) q.phase (𝓝 L)) :
    Tendsto (fun p => F p.2.2 (short Δ p.1 p.2.2) (short Δ p.2.1 p.2.2))
      q.double (𝓝 (L * q.slope ν z Δ)) := by
  refine compare_at h.general hp (f := f) (g := g) hF hG hf hg' ?_ hl
  intro K _ x hx hxc
  exact (hm hx hxc).mono_left (Filter.prod_mono (Leg.approach_le _ K) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
