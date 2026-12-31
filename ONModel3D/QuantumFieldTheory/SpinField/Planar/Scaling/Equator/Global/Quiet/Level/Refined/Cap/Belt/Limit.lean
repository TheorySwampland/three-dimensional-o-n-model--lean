module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Display
import Mathlib.Tactic.Ring

/-! The sum of the readings on both sides has a limit on every
admissible sequence, unchanged by adjoining any finite number
of cuts at each level. The number of cuts need not stay bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Set Metric Filter
open Cell (envelope Resolves Dilates)
open Surface (State one Sequence)
open Refined.Reading (Ordinary)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ} {x Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {κ b s : ℝ} {step v : ℕ → ℝ}

def double (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (step : ℕ → ℝ) (E : Set ℂ) :=
  let y := one M x Ω κ step E
  y + other (M E) x Ω y

structure Measurements (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (c : ℂ) (b : ℝ)
    (step v : ℕ → ℝ) : Prop where
  seen : ∀ᶠ n in atTop, ∃ i o, ∃ w : Display M x Ω κ c b (step n) i o, w.reading = v n

local notation "E" => ball c b
local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]

theorem Measurements.sequence (h : Measurements M x Ω κ c b step v) :
    Sequence M x Ω κ step E (fun n => part (M E) x Ω (v n)) := by
  filter_upwards [h.seen] with n hn
  obtain ⟨i,o,w,hw⟩ := hn
  rw [← hw]
  exact w.sample

theorem Measurements.limit (h : Measurements P x G.vacuum κ c b step v) (hs : State G x s)
    (hw : Window κ E) (hb : Surface.Budget P x G.vacuum κ step E) :
    Tendsto v atTop (𝓝 (double P x G.vacuum κ step E)) := by
  have hm := converge hs hw hb h.sequence
  have ho := (hm.sub_const (Corner.Mix.reading (P E) x G.vacuum)).add_const
    (Corner.Mix.reading (P E).commutant x G.vacuum)
  refine (hm.add ho).congr fun n => ?_
  unfold part
  ring

theorem measures (q : Lower.Source G τ V) (hd : Dilates G) (h : State G x s)
    (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ)
    (g : Target P κ c b) (ht : Tendsto step atTop (𝓝[>] 0))
    {γ : ℕ → Type} [∀ n, Fintype (γ n)] [∀ n, DecidableEq (γ n)]
    {L : ∀ n, γ n → Set ℂ} (hl : ∀ᶠ n in atTop, ∀ j, Window κ (L n j)) :
    ∃ v, Measurements P x G.vacuum κ c b step v ∧
      ∀ᶠ n in atTop, ∃ i o, ∃ w : Display P x G.vacuum κ c b (step n) i o,
        w.reading = v n ∧ ∀ j, Resolves (envelope κ) w.D (L n j) := by
  let A n y := ∃ i o, ∃ w : Display P x G.vacuum κ c b (step n) i o,
    w.reading = y ∧ ∀ j, Resolves (envelope κ) w.D (L n j)
  let v n := if h : ∃ y, A n y then h.choose else 0
  have hh : ∀ᶠ n in atTop, A n (v n) := by
    filter_upwards [hl, ht.eventually (g.pairs q hd h.scale)] with n hn hg
    obtain ⟨i,o,hi⟩ := hg
    obtain ⟨w,hw⟩ := display h hΩ hx ho hi hn
    have he : ∃ y, A n y := ⟨_,i,o,w,rfl,hw⟩
    unfold v
    rw [dite_eq_left he]
    exact he.choose_spec
  refine ⟨v,⟨?_⟩,hh⟩
  filter_upwards [hh] with n hn
  obtain ⟨i,o,w,he,_⟩ := hn
  exact ⟨i,o,w,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
