module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single starting depth gives the fixed aperture room, the
macroscopic prediction windows, and the separation threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

open Equator.Quiet.Profile.Price (Paid)
open Source.Expansion (counter counter_nonneg counter_le)
open Source.Tail.Remove (Charged)
open Moment.Endpoint (sensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {S : Shell F.ν A G} {q p D l b r d H U X : ℝ} {z : Site}

open Source.Tail.Band (Allow)
open Source.Tail.Remove (Watch Observer)
open Source.Tail.Outer (hole)
variable {V N R n η : ℝ}

open Filter

theorem late (S : Shell ν A G) (hb : 0 < b) (hU : Allow ν A U) (hB : 1 ≤ A)
    (ho : Opening S b) (hu : 1 ≤ U) (hδ : δ ∈ Ioc (0:ℝ) 1) (N : ℝ) :
    ∃ n : ℝ, ∀ (F : Frame) (h : ν = F.ν) {w M a q p D l},
      n ≤ M → Packet F (h ▸ S) w M a q p D l → w.u ≤ b → p ≤ δ →
      Stage F (h ▸ S) w M a q p D l b U δ ∧ N ≤ exp F.t := by
  have he := Real.tendsto_exp_atTop
  obtain ⟨N₀,ht⟩ := ready_time G hb
  have h₀ := (he.comp ((tendsto_id : Tendsto (fun M : ℝ => M) atTop atTop).const_mul_atTop G.rate))
  have h₁ : Tendsto (fun M => exp (G.c*M/4)) atTop atTop :=
    he.comp (((tendsto_id : Tendsto (fun M : ℝ => M) atTop atTop).const_mul_atTop G.rate).atTop_div_const (by norm_num))
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((eventually_ge_atTop N₀).and ((he.eventually_ge_atTop N).and
      ((he.eventually_ge_atTop (S.N:ℝ)).and ((he.eventually_ge_atTop (10^8)).and
        ((h₀.eventually_ge_atTop (100000:ℝ)).and (h₁.eventually_ge_atTop 2))))))
  refine ⟨n,?_⟩
  intro F h w M a q p D l hm hp hs hq
  subst ν
  obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇⟩ := hn M hm
  have hx := exp_le_exp.mpr hp.time
  have hz := hp.aperture.trans (hp.inner.trans hs)
  have hi : l ≤ 1/10^9 := by
    have hc : l ≤ S.T.margin*b := by
      have h' := S.T.margin_mul hb.le
      linarith only [hz,h',hb]
    exact hc.trans ho.inner
  refine ⟨⟨hp,ho,hU,hu,hB,ht M h₂,h₅.trans hx,h₄.trans hx,?_,?_,?_,hs,hq,hδ⟩,h₃.trans hx⟩
  · rw [hp.smooth]
    have hl := (exp_pos _).trans_le hp.range
    exact ⟨by positivity,(pow_le_pow_left₀ hl.le hi 2).trans (by norm_num)⟩
  · rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) h₆
  have hv := mul_nonneg G.rate.le hp.depth
  have he' := exp_le_exp.mpr (show G.c*M/4 + G.c*M/4 ≤ G.c*M by linarith only [hv])
  rw [exp_add] at he'
  exact le_trans (by linarith only [hp.large] : 8*w.L ≤ 2 * exp (G.c*M/4))
    ((mul_le_mul_of_nonneg_right h₇ (exp_pos _).le).trans he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
