module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Limit
import Mathlib.Tactic.Linarith

/-! At a fixed source time, the decay estimate in every chart
and ordinary information across one fixed gap suffice for all
orientations on the latitude patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric Filter MeasureTheory
open Loop.Time
open Loop.Ratio (radius)
open Refined.Cell (envelope)
open Refined.Latitude (belt widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {θ r : ℝ} {φ : ℂ → ℂ} {f : Aim → Aim} {p q : Aim} {i : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {W E : ℝ → Set ℂ} {z : ℝ × ℝ}

structure Bundle (G : Ground H) (x : H) (τ : ℕ → ℝ) (V : Filter Light.Index) where
  source : Lower.Source G τ V
  scale : Cell.Dilates G
  scene : ∀ z ∈ Loop.patch, Scene G x (Level.orbit z) (radius z)
  room : ∀ z ∈ Loop.patch, ∀ A E, ball 0 (5/2) ⊆ A → E ⊆ ball 0 2 →
    Reading.Inside (Table.net G z) A x G.vacuum E

def price (G : Ground H) (x : H) (z : ℝ × ℝ) (E : Set ℂ) (d : ℝ) :=
  Surface.one (Table.net G z) x G.vacuum (radius z) (Dyadic.step d) E -
    Corner.Mix.reading (Table.net G z E) x G.vacuum

def Equal (G : Ground H) (x : H) (z : ℝ × ℝ) (E E' : Set ℂ) : Prop :=
  ∀ d ∈ Ioo (1:ℝ) 2, ∀ d' ∈ Ioo (1:ℝ) 2,
    Cap.Select.Aligned (radius z) d E → Cap.Select.Aligned (radius z) d' E' →
      price G x z E d = price G x z E' d'

variable [TopologicalSpace.SeparableSpace H]

theorem Bundle.enclosed (h : Bundle G x τ V) (i : Bool) (ht : θ ∈ belt)
    (hp : p.Safe) (hq : q.Safe) (w : Sleeve W) :
    ∀ᵐ r : ℝ, r ∈ widths → Enclosed (Table.net G (θ,r)) x G.vacuum (radius (θ,r))
      (W r) (combine i p q θ r) := by
  filter_upwards [joint_window i h.source h.scale ht hp hq w] with r he hr
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hr⟩
  have hh := geometry i hp hq ht hr
  have hv : ball (0:ℂ) 4 ⊆ envelope (radius (θ,r)) := ball_subset_ball (Cell.chart_large (ratio_mem hz)).le
  exact ⟨⟨w.opened r hr,(w.outer r hr).trans hv,w.circles r hr⟩,⟨hh.1,
    hh.2.1.trans ((ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)).trans hv),hh.2.2⟩,
    w.inner r hr,hh.2.1,he hr,h.room _ hz _ _ (w.inner r hr) hh.2.1⟩

theorem Bundle.move (h : Bundle G x τ V) (i : Bool) (ht : θ ∈ belt)
    (hp : p.Safe) (hq : q.Safe) (hp' : (f p).Safe) (hq' : (f q).Safe) (m : Move G x θ φ f) :
    ∀ᵐ r : ℝ, r ∈ widths → Equal G x (θ,r) (combine i p q θ r) (combine i (f p) (f q) θ r) := by
  filter_upwards [h.enclosed i ht hp hq (pattern_sleeve ht),h.enclosed i ht hp' hq' m.frame]
    with r he he' hr
  obtain ⟨U,hu⟩ := m.transport ht hr
  obtain ⟨F,hf⟩ := m.rule r hr
  have hw := he' hr
  rw [← m.image ht hr i hp hq hp' hq'] at hw ⊢
  exact fun _ hd _ hd' => (h.scene (θ,r) ⟨ht,hr⟩).rotate hu (he hr) hw hf hd hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
