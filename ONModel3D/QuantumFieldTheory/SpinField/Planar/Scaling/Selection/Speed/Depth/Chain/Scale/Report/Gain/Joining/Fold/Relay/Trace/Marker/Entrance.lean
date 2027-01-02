module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Late
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The enlarged central box controls the concentric inner sensor uniformly on every translated arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Reference WordJet Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Positive (inner Ready)
open Relay.Layout (Zone)
open Exchange.Cost (Rate)
open scoped Topology

variable {m N k : ℕ}

theorem entrance (hm : 1 < width m) (hN : 1 ≤ N) (n₀ : ℕ) (τ ρ : Spacing) :
    ∀ᶠ j : ℕ in atTop, ∀ {p : Site} {R r : Spacing}, Zone m N j p R ρ τ r →
      (j:ℝ)^(4*N+8) ≤ r.val → r.val ≤ (width m:ℝ)^j →
      Ready m j n₀ τ ρ r ∧ Zone m N j p R (inner ρ) τ r := by
  by_cases h : ∃ R : Spacing, R.val ≤ 1/4096 ∧ 64*ρ.val ≤ R.val ∧ τ.val ≤ 1
  · obtain ⟨S,hS,hρ,hτ⟩ := h
    have hu : ρ.val ≤ 1 := by linarith only [hρ,hS]
    have hi : (inner ρ).val ≤ ρ.val := by
      exact (le_mul_of_one_le_left (inner ρ).property.le (by norm_num : (1:ℝ) ≤ 16)).trans (Positive.inner_le ρ)
    have hi' : 64*(inner ρ).val ≤ S.val := by linarith only [hi,hρ]
    filter_upwards [Positive.ready hm N n₀ hτ hu,Layout.available hm hN hS hi' hτ 1]
      with j hr hz p R r h hl hh
    have ht := hz 0 (by simp) r hl (by rwa [one_mul])
    exact ⟨hr r hl hh,h.base,h.exponent,h.large,h.small,by linarith only [h.sensor,hi],
      h.short,ht.lower,h.upper⟩
  exact .of_forall fun _ _ R _ hz => (h ⟨R,hz.small,hz.sensor,hz.short⟩).elim

theorem margin (p : Rate k) (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, M*exp (3*(p.high/2)*j) ≤ p.B j := by
  filter_upwards [Clock.large (show 0 < 3*(p.high/2) by have := p.positive; positivity) M]
    with j hj
  refine (mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq ?_
  rw [← exp_add,Rate.B]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
