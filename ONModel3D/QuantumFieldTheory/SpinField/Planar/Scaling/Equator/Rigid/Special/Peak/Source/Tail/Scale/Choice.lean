module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Physical.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate estimates fixed before the sample from estimates on the current window. The price of the reference coefficient is allowed to grow with distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Scale

variable {s : Schedule ν B} {W : Lattice.Window} {J U : ℝ} {n : ℕ}

structure Choice {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    (s : Schedule ν B) (n : ℕ) (b A ε r C U J : ℝ) : Prop where
  positive : 0 < b
  tiny : s.T.margin*b ≤ 1/10^9
  probe : 34*b < r
  order : 0 < A
  room : 30 ≤ A*(s.σ/2)
  thin : ε ∈ Ioc (0:ℝ) (1/1000)
  cost : 0 ≤ s.C
  holder : C ≤ s.H
  high : (2*C)*2^(17/4:ℝ) ≤ B
  bounded : 1 ≤ s.M
  large : U ≤ s.M
  cap : turn s.P U ≤ s.M
  pair : Shield.Separation s.N n
  prices : ∃ K ≥ (1:ℝ), ∃ D p, Band.Allow ν B K ∧
    Outer.Estimate ν p D J ∧ 1+30*ε ≤ p

structure Fit {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    (s : Schedule ν B) (n : ℕ) (F : Frame) (W : Lattice.Window)
    (b a q x J : ℝ) : Prop where
  slice : Cloud.Slice F s.C a q x W.v
  prepared : Cloud.Prepared s.P F W.v
  slow : q ≤ s.σ/2
  smooth : F.ρ = W.v^2
  left : W.u ∈ Icc W.v b
  right : W.v ≤ b
  time : max 1 (n:ℝ) ≤ s.T.margin*b*exp F.t
  fine : F.ρ ≤ 1/10^10
  size : s.P.n ≤ ⌈1*exp F.t⌉₊
  outer : J ≤ exp F.t

theorem estimate (h : Choice s n b A ε r C U J) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Frame} {W : Lattice.Window} {a q x M : ℝ}
    {ω dω : Point 2 → ℝ} {z : Site},
    Fit s n F W b a q x J → Physical.Mass F W B U →
    Physical.Arc F W M C r ω dω → Remove.Watch F a R ε →
    ‖F.position z‖ = R → W.v ≤ R^(-A) →
    (∀ y, ‖y‖ ≤ R → |F.coefficient 1 (ω y) / a| ≤ s.D*R^ε) →
    |F.response W.u W.v z (cut W.f) ω dω / a^2| ≤ (2*C^2)*R^(-4-4*ε) := by
  obtain ⟨K,hK,D,p,hk,ho,hp⟩ := h.prices
  filter_upwards [short h.cost h.positive h.thin h.room,
    Remove.small h.thin hp s.P.A K s.N D s.M,
    Physical.response_bound (half_pos s.exponent.1) h.room h.thin s.M,
    (tendsto_rpow_neg_atTop h.order).eventually_le_const h.positive,
    eventually_gt_atTop (C+1), eventually_ge_atTop J,
    eventually_ge_atTop (10^8:ℝ)] with R hr he hd hb hC hJ hR
  intro F W a q x M ω dω z hf hm hu hw hz hv hc
  have hν := hf.prepared.state
  subst ν
  have hs : Stage F (stretch s (R^ε)) z ω a W.v q x b W.u W.v R ε := by
    have ht := hf.prepared
    refine ⟨hf.slice,⟨ht.time,ht.smooth,ht.fine,ht.room,ht.small⟩,hf.slow,hf.smooth,hf.left,
      ⟨le_rfl,hf.right⟩,h.tiny,hz,hR,?_,⟨n,h.pair,hf.time⟩,hw,hr.2,hf.fine,hf.size,
      h.bounded,h.thin.1,⟨K,hK,D,p,J,hk,ho,hJ,hf.outer,he⟩⟩
    intro j hj
    apply hc (F.position j)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · rw [Frame.position_zero,norm_zero]
      linarith only [hR]
    exact hz.le
  exact hd (S := stretch s (R^ε)) rfl rfl hs hr.1 ⟨hv,hb⟩ hu h.high h.probe hC h.holder hm h.large h.cap

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
