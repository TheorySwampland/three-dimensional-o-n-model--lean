module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Middle.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reinsert the local source on each real member of a signed segment, then differentiate the resulting family. -/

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
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Middle

variable {U : ℝ}

theorem real_bound (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Frame} {B : ℝ} {S : Schedule F.ν B}
    {a l q x b u v M U : ℝ} {z : Site} {f ω : Point 2 → ℝ},
    Stage F S z ω a l q x b u v R ε → Short S b ε A R → R^(-A) ∈ Icc l b →
    Patch F S z f M U b R → |F.pair u v z f ω / a^2| ≤ R^(-4-10*ε) := by
  filter_upwards [positive hε A] with R he
  intro F B S a l q x b u v M U z f ω hs hr hv h
  have hw := h.window hs
  have hh : Window F S.P (base F z f) (bump F z f R) S.M :=
    {hw with bounded := hw.bounded.trans h.unit}
  have hp := he hr hh hv (fun t ht => h.line hs ht) (h.at_zero hs)
  rw [← moved,finish F z f (zero_lt_one.trans_le hr.big)] at hp
  exact hp

theorem Patch.control (h : Patch F S z f M U b R) (hr : 1 ≤ R)
    (j : Site) (hj : j ∈ ({0,z} : Finset Site)) :
    Cloud.Regular f (F.position j) S.σ S.H b := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact h.center
  intro y hy
  exact (h.remote y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right S.holder (rpow_le_one_of_one_le_of_nonpos hr (by norm_num)))
    (rpow_nonneg dist_nonneg _))

theorem derivative (hκ : 0 < κ) (hA : 30 ≤ A*κ)
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (J : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Frame} {B : ℝ} {S : Schedule F.ν B}
    {a l q x b u v M U : ℝ} {z : Site} {f g ω : Point 2 → ℝ},
    S.σ/2 = κ → S.M = J → Stage F S z ω a l q x b u v R ε → Short S b ε A R →
    R^(-A) ∈ Icc l b → CompactSource g →
    (∀ t : ℝ, |t| ≤ 1 → Patch F S z (affine f g t) M U b R) →
    |deriv (Expansion.response F a u v z f g ω) 0| ≤ R^(-4-4*ε) := by
  filter_upwards [real_bound hε A,differentiate hκ hA hε J] with R he hd
  intro F B S a l q x b u v M U z f g ω hσ hJ hs hr hv hg h
  have hf : CompactSource f := by
    simpa only [affine,zero_smul,add_zero] using (h 0 (by norm_num)).source.toCompactSource
  refine hd hσ hJ hr hv (hs.line ⟨S.P.free,hs.ready.smooth,hf,hg,
    fun t ht => (h t ht).source,fun t ht => (h t ht).mass.trans (h t ht).unit⟩
    (fun t ht => (h t ht).control hr.big)) ?_
  intro t ht
  exact he hs hr hv (h _ (Expansion.half_mem ht))

end Middle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
