module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a single schedule for all pairs in a bounded chart.
The outer aperture is proportional to the actual separation,
and the innermost radius may be taken right down to the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Optics (window)
open Expansion (affine Segment Schedule Line)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ} {g : Control}

def width (S : Frame.Shell ν B g) (y : Point 2) := S.μ/2 * ‖y‖

theorem width_pos (S : Frame.Shell ν B g) (hy : y ≠ 0) : 0 < width S y :=
  mul_pos (half_pos S.fraction.1) (norm_pos_iff.mpr hy)

theorem width_small (S : Frame.Shell ν B g) (hy : ‖y‖ ≤ 2) :
    34 * width S y ≤ 1 ∧ width S y ≤ ‖y‖ ∧ width S y ≤ 1 := by
  have hm := S.fraction.2
  rw [Frame.Shell.δ] at hm
  have ht := mul_le_mul_of_nonneg_right (show S.μ/2 ≤ 1/100 by linarith only [hm]) (norm_nonneg y)
  unfold width
  refine ⟨?_,?_,?_⟩ <;> linarith only [norm_nonneg y,ht,hy]

def atSite (F : ℕ → Frame) (y : Point 2) (i : ℕ) := Lattice.siteAt (F i) y

theorem prices (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2) (S : Frame.Shell ν (2*B) g)
    (hB : 0 < B) (hH : 1 ≤ H) :
    ∃ Q : Schedule ν (2*B), Q.σ = S.σ ∧
      ∀ {f L : Point 2 → ℝ} {y : Point 2}, Input B H f L y → y ≠ 0 → ‖y‖ ≤ 2 →
        ∀ᶠ i in u, Line (F i) ((h.setup.state i).symm ▸ Q)
          (a i) (l i) (r i) (x i) (width S y) (l i) (l i) (atSite F y i)
          (window f i) (window f i) L := by
  obtain ⟨M,hM⟩ := mass h A hB
  obtain ⟨D,hD⟩ := lengths h H
  let Q : Schedule ν (2*B) := ⟨S.P,S.T,C,S.K,2*H,D,M,S.D,S.σ,
    by positivity,S.edge,S.edge_pos,by positivity,S.separate.pos.le,S.holder⟩
  refine ⟨Q,rfl,?_⟩
  intro f L y hf hy hy'
  have hb := width_pos S hy
  have hh : S.T.margin*width S y = 1/10000000 * (‖y‖/2) := by
    rw [width,show S.T.margin * (S.μ/2 * ‖y‖) = S.T.margin*S.μ * (‖y‖/2) by ring,S.ratio]
    rfl
  have hz : Tendsto (fun i => (F i).position (atSite F y i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  have ho : Tendsto (fun i => (F i).position ((0 : ℕ → Site) i)) u (𝓝 0) := by
    simp [Frame.position_zero]
  have hi : ∀ᶠ i in u, l i ≤ l i := Eventually.of_forall fun _ => le_rfl
  refine Expansion.visit (S := Q) h (Eventually.of_forall hρ) hi h.hole hi h.hole hz
    ?_ hb ?_ S.separate (hM.mono fun _ hm => hm hf) ?_ ?_
  · change 8*(S.T.margin*width S y) ≤ 1
    rw [hh]
    linarith only [hy']
  · change 10000000*(S.T.margin*width S y) < ‖y‖
    rw [hh]
    linarith only [norm_pos_iff.mpr hy]
  · filter_upwards [hD hf.continuous (hf.length y hy') hz,
      hD hf.continuous (hf.length 0 (by norm_num)) ho] with i h₁ h₂ p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact h₂
    exact h₁
  have hσ : S.σ ∈ Ioc (0:ℝ) 1 :=
    ⟨S.holder.1,by linarith only [S.reserve,S.small.2]⟩
  have hn : Tendsto (fun i : ℕ => (i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.mono_left h.setup.large
  filter_upwards [hn.eventually_ge_atTop (‖y‖+2),hz.eventually (Metric.closedBall_mem_nhds y one_pos)]
    with i h₁ h₂ t ht p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl
  · rw [Frame.position_zero]
    exact hf.regular hσ ht (p := 0) (by simp) (by simp) (width_small S hy').1
      (by rw [norm_zero]; linarith only [h₁,norm_nonneg y])
  exact hf.regular hσ ht (p := y) (by simp) h₂ (width_small S hy').1 h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
