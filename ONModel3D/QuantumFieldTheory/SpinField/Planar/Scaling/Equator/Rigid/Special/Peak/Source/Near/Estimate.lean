module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Near.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the uniform vacuum subtraction from deep visits
to each fixed continuous source, with common constants even as
the far support and the separation vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Critical Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Optics (Whole window)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {C U B p J : ℝ} {a r x l M : ℕ → ℝ} {φ : ℝ → ℝ} {g : Control}

def Bound (S : Frame.Shell ν B g) (p J U : ℝ)
    {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X) (φ : ℝ → ℝ) : Prop :=
  ∀ R ≥ (1:ℝ), ∀ f ω : Point 2 → ℝ, Whole f → (∀ y, f y ∈ Icc (0:ℝ) B) →
    ContDiff ℝ 1 f → Continuous ω →
    (∀ z, ‖z‖ ≤ 1 → ∀ y, dist y z ≤ 34*S.μ → |f y - f z| ≤ R * dist y z ^ S.σ) →
    (∀ z, ‖z‖ ≤ 1 → exp (2*p*|ω z|) ≤ R) →
    ∀ y ≠ 0, S.W*‖y‖ ≤ 1/8 →
      |compactPair A φ f ω 0 y - vacuum U y| ≤ J * R^2 * ‖y‖^(-5+S.η)

theorem estimate {F : ℕ → Frame} (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hU : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x))
    (S : Frame.Shell ν B g) (hp : 0 < p) (hJ : 0 < J)
    (hm : Tendsto M u atTop)
    (hv : ∀ᶠ i in u, (F i).NearExchange ((h.setup.state i).symm ▸ S) (M i) (a i) (l i) J p) :
    ∃ K > (0:ℝ), Bound S p K U A φ := by
  refine ⟨J*(3/4:ℝ)^(-5+S.η),by positivity,?_⟩
  intro R hr f ω hf hB hs hw hh hω y hy hy'
  let z (i) := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  have h₀ := pair_limit h A hf (fun y => (hB y).1) hs hw hz hy
  have h₁ := free_limit A h.setup hU hz hy
  have hd := norm_pos_iff.mpr hy
  let d := 3/4*‖y‖
  have h₂ : 0 < d := by unfold d; positivity
  have h₃ : S.W*d ≤ 1/8 := by unfold d; linarith only [hy']
  have hl := h.hole.eventually_le_const (mul_pos S.fraction.1 h₂)
  refine le_of_tendsto (h₀.sub h₁).abs ?_
  filter_upwards [hv,hl,h.slice,(hm.const_mul_atTop hp).eventually_ge_atTop (log R),
    (tendsto_natCast_atTop_atTop.mono_left h.setup.large).eventually_ge_atTop (34*S.μ),
    hz.norm.eventually_const_le (show d < ‖y‖ by unfold d; linarith),
    hz.norm.eventually_le_const (show ‖y‖ < 2*d by unfold d; linarith)]
    with i hi hi' hi'' h₄ h₅ h₆ h₇
  have hi₀ (G : Frame) (he : G.ν = ν)
      (hc : G.NearExchange (he.symm ▸ S) (M i) (a i) (l i) J p)
      (h₈ : ‖G.position (z i)‖ ∈ Icc d (2*d)) :
      |G.pair (l i) (l i) (z i) (window f i) ω - free G (z i)| ≤
        J*R^2*a i^2*d^(-5+S.η) := by
    subst ν
    have he' := (zero_le_one.trans hr)
    exact (hc R hr R R (abs_of_nonneg he').le (abs_of_nonneg he').le _ _
      (pair_source hf hB hp hr h₄ hh hω h₅) _ le_rfl _ hi' h₃).1 _ h₈
  have ha := hi''.size
  rw [← sub_div,abs_div,abs_of_pos (pow_pos ha 2),div_le_iff₀ (pow_pos ha 2)]
  refine (hi₀ _ (h.setup.state i) hi ⟨h₆,h₇⟩).trans_eq ?_
  rw [show d = 3/4*‖y‖ from rfl,mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hd.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near
end
