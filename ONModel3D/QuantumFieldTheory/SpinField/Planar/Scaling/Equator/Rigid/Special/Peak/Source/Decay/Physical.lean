module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Limit
import Mathlib.Tactic.Linarith

/-! A compact cutoff on each lattice can tend to infinity at
any rate. All orders in the tilt converge to the same analytic
series on the whole chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal
open Critical Stress.Fixed
open Mixed (Symbol Table)
open Equator.Quiet.Profile.Insertion (Frame)

variable {m : ℕ} {δ M : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}

def Truncated (δ M : ℝ) (y : Config 2 m) (f : Point 2 → ℝ) : Prop :=
  Hollow δ M y f ∧ ∃ R, Holes δ R M y f

def Applied (M : ℝ) (f : Point 2 → ℝ) : Prop :=
  Truncated 1 M (Fin.elim0 : Config 2 0) f ∧ 0 ≤ f

theorem Applied.compact (h : Applied M f) : ∃ R, Background R M f :=
  ⟨_,h.1.2.choose_spec,h.2⟩

theorem physical (A : Table u ν (time F) X) (v : Fin m → Symbol)
    (h : Setup u F ν X) (hz : Tendsto (centers F z) u (𝓝 y))
    (he : ∀ᶠ i in u, Truncated δ M (centers F z i) (g i)) (hg : tracks u g f) :
    Tendsto (fun i => tilt (F i) (X i) v (z i) (g i)) u (𝓝 (value A v y f)) := by
  have hd := he.exists.choose_spec.1.size.1
  let b := δ/2
  let w (i) := spread (F i).ρ (g i)
  have hw : tracks u w f :=
    hg.spread_limit h.large (he.mono fun _ hi => hi.1.measurable) h.smooth h.limit
  have hb : 2*b = δ := mul_div_cancel₀ _ two_ne_zero
  have hr := h.limit.eventually_le_const (half_pos hd)
  have hf : ∀ᶠ i in u, Hollow b (M*64) (centers F z i) (w i) := by
    filter_upwards [he,h.smooth,hr] with i hi hp hl
    exact Hollow.spread (by rw [hb]; exact hi.1) hp hl
  have hh := tilt_limit A v h hz hf hw
  obtain ⟨_,_,hp⟩ := h.price
  refine hh.congr' ?_
  filter_upwards [he,h.smooth,hr,hp 1 one_pos] with i hi hi' hl hX
  obtain ⟨R,hR⟩ := hi.2
  have h' : Holes (2*b) R M (centers F z i) (g i) := by rwa [hb]
  have hs := h'.smoothed hi' hl
  refine Eq.trans ?_ (expand v (z i) hi' hX.1 hR.compact hs)
  exact tsum_congr (term_eq v (F i) (X i) (z i) hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
