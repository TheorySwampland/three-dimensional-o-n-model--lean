module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single real price bounds the vacuum-subtracted response
for every aperture proportional to the separation, including
the transition to the outer annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Optics (window)
open Expansion (affine response curve Schedule)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H U J : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ} {g : Control}

def annulus (Q : Schedule ν B) (S : Frame.Shell ν B g) (U : ℝ) :=
  Q.charge (inner S) + U^2 * (inner S)^(-(6:ℝ))

def realPrice (Q : Schedule ν B) (S : Frame.Shell ν B g) (U H J : ℝ) :=
  max (annulus Q S U) (J * reserve H ^ 2 + 1)

theorem away (S : Frame.Shell ν B g) (Q : Schedule ν B)
    {G : Frame} (he : G.ν = ν) {a l q x : ℝ} {z : Site}
    (hi : Expansion.Line G (he.symm ▸ Q) a l q x (width S y) l l z f f L)
    (hy' : ‖y‖ ≤ 2) (h : 1/8 ≤ S.W*‖y‖)
    (U : ℝ) {t : ℝ} (ht : |t| ≤ 1/2) :
    |response G a l l z f f L t - vacuum U y| ≤ annulus Q S U := by
  subst ν
  have hb := outside S h
  exact (abs_sub ..).trans (add_le_add ((hi.charge ht).trans (anti Q (inner_pos S) hb))
    (vacuum_price (inner_pos S) (hb.trans (width_small S hy').2.1) _))

theorem gain (S : Frame.Shell ν B g) (hy : y ≠ 0) (hy' : ‖y‖ ≤ 2) :
    1 ≤ width S y ^ (-5+S.σ/2) :=
  one_le_rpow_of_pos_of_le_one_of_nonpos (width_pos S hy) (width_small S hy').2.2
    (by linarith only [S.reserve,S.small.2])

theorem real_bound (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2) (S : Frame.Shell ν (2*B) g)
    (hc : Near.Bound S 1 J U A φ) (hJ : 0 < J) (Q : Schedule ν (2*B))
    (hB : 0 < B) (hf : Input B H f L y) (hy : y ≠ 0) (hy' : ‖y‖ ≤ 2)
    (hQ : ∀ᶠ i in u, Expansion.Line (F i) ((h.setup.state i).symm ▸ Q)
      (a i) (l i) (r i) (x i) (width S y) (l i) (l i) (atSite F y i)
      (window f i) (window f i) L) :
    ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1/2 →
      |lattice F a l f L y i t - vacuum U y| ≤
        realPrice Q S U H J * width S y ^ (-5+S.σ/2) := by
  have hg := gain S hy hy'
  rcases le_total (S.W*‖y‖) (1/8) with hw|hw
  · have hu := uniform h A hρ hB hf hy (fun _ ht => local_bound S A hc hB hf hy hw ht)
    filter_upwards [hu] with i hi t ht
    refine (hi t ht).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hg))
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (vacuum_scale S hy hy') (by positivity)) hg
  filter_upwards [hQ] with i hi t ht
  have he := away S Q (h.setup.state i) hi hy' hw U ht
  exact (he.trans (le_max_left ..)).trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans (he.trans (le_max_left ..))) hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
