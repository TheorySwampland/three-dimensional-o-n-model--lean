module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous bounds on the physical and spherical units of
the source throughout the active compact angular patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}


structure Units (t s : ℝ) (x : Point 2) (v K : ℝ) : Prop where
  one : 1 ≤ K
  time : v ∈ Icc (0:ℝ) 1
  center : ‖x‖ ≤ K
  positive : 0 < s
  curvature : s ≤ K
  inverse : s⁻¹ ≤ K
  scale : exp t * U s x v ≤ K
  small : (exp t * U s x v)⁻¹ ≤ K
  chart : chartScale t s x ≤ K
  shell : (chartScale t s x)⁻¹ ≤ K

def unitBound (t s : ℝ) (x : Point 2) (v : ℝ) :=
  let j := exp t * U s x v
  let k := chartScale t s x
  max (max (max 1 ‖x‖) (max s s⁻¹)) (max (max j j⁻¹) (max k k⁻¹))

theorem units (hu : (u : Filter ℕ) ≤ atTop) (ht : Tendsto τ u (𝓝 t))
    (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (H : WindowBound n) :
    ∃ K > (0:ℝ), ∀ᶠ i in u, ∀ v ∈ Icc (0:ℝ) 1, ∀ x,
      Cap.window n (atPoint (σ i) x) ≠ 0 → Units (τ i) (σ i) x v K := by
  obtain ⟨R,_,hr⟩ := active_chart hs hp H
  let g (t s : ℝ) (p : Angles) := unitBound t s p.2 p.1
  have hf : Varying u (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Point 2) R)
      (fun i => g (τ i) (σ i)) (g t s) := by
    rintro ⟨v,x⟩ _ p hh
    have hv := (tendsto_nhdsWithin_iff.mp hh).1.fst_nhds
    have hx := (tendsto_nhdsWithin_iff.mp hh).1.snd_nhds
    have hq := curvature_limit hs hx
    have ha := Q_nonneg hp.le x
    have hv' : Tendsto (fun i => U (σ i) (p i).2 (p i).1) u (𝓝 (U s x v)) :=
      (hq.const_add 1).div (((hv.pow 2).mul hq).const_add 1) (by positivity)
    have hj := ht.rexp.mul hv'
    have hk : Tendsto (fun i => chartScale (τ i) (σ i) (p i).2) u (𝓝 (chartScale t s x)) :=
      (ht.add ((hq.const_add 1).log (D_pos hp.le x).ne')).rexp.div hs.sqrt
        (Real.sqrt_pos.mpr hp).ne'
    exact (((tendsto_const_nhds (x := (1:ℝ))).max hx.norm).max (hs.max (hs.inv₀ hp.ne'))).max
      ((hj.max (hj.inv₀ (mul_pos (exp_pos t) (U_pos hp.le x v)).ne')).max
        (hk.max (hk.inv₀ (chartScale_pos t hp x).ne')))
  obtain ⟨K,hK,h⟩ := hf.bounded_on hu (isCompact_Icc.prod (isCompact_closedBall ..))
  refine ⟨K,hK,?_⟩
  filter_upwards [h,hr,hs.eventually_const_lt hp] with i hi hr' hs' v hv x hx
  have he := (le_abs_self _).trans (hi (v,x)
    ⟨hv,by rw [Metric.mem_closedBall,dist_zero_right]; exact hr' _ hx⟩)
  simp only [g,unitBound,max_le_iff] at he
  exact ⟨he.1.1.1,hv,he.1.1.2,hs',he.1.2.1,he.1.2.2,
    he.2.1.1,he.2.1.2,he.2.2.1,he.2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
