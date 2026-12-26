module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Rigid.Regular

/-! Independence of the lattice representatives for an arbitrary reading
with the cut estimate. The geometric reduction from Harmonic.Spatial
removes ties of projected positions by a fixed small displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial
open scoped Topology

universe u
variable {ι : Type} {F : ℕ → (ι → Site) → ℝ} {α : Type u} {f : Filter α}
    {v : α → ℕ} {X : ι → Point 2} {x y : α → ι → Site}

private theorem Motion.pass (h : Motion.{u} F) (hv : Tendsto v f atTop)
    (hi : Function.Injective X) {p : Projection} {P : ι → Prop} [DecidablePred P] {t : ℝ}
    (hc : Cuts p P t X 0)
    (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x y, Lift f v x (displaced p P (-s) X) →
      Lift f v y (displaced p P (-s) X) →
      Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0))
    (hx : Lift f v x X) (hy : Lift f v y X) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0) := by
  obtain ⟨K,hK,hcost⟩ := h hv hi hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s,hs,he,hR⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (by positivity : 0 < ε / (4*K))).filter_mono
      nhdsWithin_le_nhds).and hr)).exists
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp he
  let m (a : α) := ⌊s * 2^(v a)⌋₊
  let shift (z : α → ι → Site) := move p P (fun a => -(m a : ℤ)) z
  have hd := floor_limit hv hs
  have ht := hR (shift x) (shift y) (hx.move p P hd) (hy.move p P hd)
  rw [Metric.tendsto_nhds] at ht
  filter_upwards [hcost x hx,hcost y hy,ht (ε/2) (by positivity)] with a h₁ h₂ h₃
  have hstep : K * ((m a : ℝ) / 2^(v a)) ≤ K*s := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))) hK.le
  have hx' : |F (v a) (x a) - F (v a) (shift x a)| ≤ K*s := (h₁ (m a)).trans hstep
  have hy' : |F (v a) (y a) - F (v a) (shift y a)| ≤ K*s := (h₂ (m a)).trans hstep
  rw [Real.dist_eq,sub_zero,abs_lt] at h₃ ⊢
  rw [abs_le] at hx' hy'
  constructor <;> linarith only [h₃,hx',hy',hsmall]

/-- Any two lifts of the same configuration of distinct physical points
give asymptotically equal readings. No hypothesis on a charged
normalization or on convergence of either reading is needed. -/
theorem Motion.rigid [Fintype ι] (h : Motion.{u} F) (hv : Tendsto v f atTop)
    (hi : Function.Injective X) (hx : Lift f v x X) (hy : Lift f v y X) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0) := by
  let Q (Y : ι → Point 2) := Function.Injective Y → ∀ x y,
    Lift f v x Y → Lift f v y Y → Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0)
  suffices hQ : Q X from hQ hi x y hx hy
  refine WellFounded.induction (C := Q)
    (measure fun Y : ι → Point 2 => (equalities Y).card).wf X ?_
  intro Y ih hin a b ha hb
  by_cases hreg : Spatial.Regular Y
  · exact h.regular hv hin hreg ha hb
  obtain ⟨p,P,hP,t,hc,hr⟩ := reduce hin hreg
  exact h.pass hv hin hc (hr.mono fun _ hs => ih _ hs.2 hs.1) ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
