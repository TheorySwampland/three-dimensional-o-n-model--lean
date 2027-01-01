module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Physical.Patch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the logarithmic derivative in physical coordinates. The two local contributions vanish and the scale correction is common to the whole chart. -/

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


namespace Physical

variable {W : Lattice.Window} {U : ℝ} {dω : Point 2 → ℝ}

theorem response_eq (h : Arc F W M C r ω dω)
    (hs : Stage F S z ω a l q x b u v R ε) (hr : 34*b < r) (hR : C+1 < R) :
    deriv (Expansion.response F a u v z (F.source (cut W.f) ω)
      (variation F W C ω dω) ω) 0 =
        scale C * (F.response u v z (cut W.f) ω dω / a^2) := by
  have hy : IsBoundedObservable F.A := by
    have he := hs.watch.distant.reading.bounded.smul a
    rw [Reference.scalar,smul_inv_smul₀ hs.slice.size.ne'] at he
    exact he
  have hz : dω (F.position z) = 0 := h.data.remote
    (show C+1 < ‖F.position z‖ by rw [hs.distance]; exact hR) (by simp)
  have h₀ : dω 0 = 0 :=
    h.data.zero (by rw [norm_zero]; linarith only [hr,hs.aperture.1])
  rw [variation,Tangent.effect_eq,Expansion.identity h.free hs.ready.smooth hy
    (cut_smooth W.f).continuous (cut_compact h.radius) h.length h.probe]
  simp only [hz,h₀,mul_zero,zero_mul,sub_zero]
  rfl

theorem response_bound (hκ : 0 < κ) (hA : 30 ≤ A*κ)
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (J : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Frame} {B : ℝ} {S : Schedule F.ν B}
    {a l q x b u v M U C r : ℝ} {z : Site} {W : Lattice.Window} {ω dω : Point 2 → ℝ},
    S.σ/2 = κ → S.M = J → Stage F S z ω a l q x b u v R ε → Short S b ε A R →
    R^(-A) ∈ Icc l b → Arc F W M C r ω dω →
    (2*C)*2^(17/4:ℝ) ≤ B → 34*b < r → C+1 < R →
    C ≤ S.H → Mass F W B U → U ≤ S.M → turn S.P U ≤ S.M →
    |F.response u v z (cut W.f) ω dω / a^2| ≤ (2*C^2)*R^(-4-4*ε) := by
  filter_upwards [Middle.derivative hκ hA hε J] with R hd
  intro F B S a l q x b u v M U C r z W ω dω hσ hJ hs hh hv h hb hr hR hH hm hu hc
  have he := hd hσ hJ hs hh hv (f := F.source (cut W.f) ω) h.compact
    (fun _ ht => h.patch hs hb hr hR hH hm hu hc ht)
  have hp := zero_lt_one.trans_le h.unit
  rw [response_eq h hs hr hR,abs_mul,scale,abs_of_pos (by positivity),
    ← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm] at he
  exact he

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
