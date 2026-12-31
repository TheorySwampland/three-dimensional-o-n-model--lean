module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Limit
import Mathlib.Tactic.Linarith

/-! On the physical disk both one-sided readings are obtained from
the single fixed belt, with no cost paid outside it in the limiting
half edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric Filter
open Refined.Cell (envelope)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State Sample one)
open Refined.Transverse (Circles)
open Refined.Reading (Ordinary)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {u s a b δ i o : ℝ} {c : ℂ} {step : ℕ → ℝ}

def LevelValue (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (c : ℂ)
    (b δ i o a v : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ),
    Fixture M x Ω u c b δ i o a D f ∧ middle u c b i o a D f = v

def insideValue (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (step : ℕ → ℝ)
    (c : ℂ) (b i o : ℝ) :=
  front M x Ω c b i o + edge M x Ω u step (ball c b) (ring c i o)

def outsideValue (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (step : ℕ → ℝ)
    (c : ℂ) (b i o : ℝ) :=
  rear M x Ω c b i o + edge M x Ω u step (ball c b) (ring c i o)

local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]

theorem values (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (ho : Ordinary P x G.vacuum u) (g : Pair P u c b δ i o)
    (hs : Tendsto step atTop (𝓝[>] 0)) :
    ∃ v : ℕ → ℝ, ∀ᶠ n in atTop, LevelValue P x G.vacuum u c b δ i o (step n) (v n) := by
  let v n := if hh : ∃ y, LevelValue P x G.vacuum u c b δ i o (step n) y then hh.choose else 0
  refine ⟨v,?_⟩
  have ht := (hs.mono_right nhdsWithin_le_nhds).eventually_lt_const (half_pos g.step)
  filter_upwards [hs.eventually self_mem_nhdsWithin,ht] with n hn hu
  obtain ⟨ι,h₁,h₂,D,f,hf⟩ := fixture h hΩ hx ho g hn (by linarith only [hu])
  have he : ∃ y, LevelValue P x G.vacuum u c b δ i o (step n) y := ⟨_,ι,h₁,h₂,D,f,hf,rfl⟩
  unfold v
  rw [dite_eq_left he]
  exact he.choose_spec

theorem readings (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (ho : Ordinary P x G.vacuum u) (g : Pair P u c b δ i o)
    (hs : Tendsto step atTop (𝓝[>] 0))
    (hb : Surface.Budget P x G.vacuum u step (ball c b)) :
    let y := one P x G.vacuum u step (ball c b)
    y = insideValue P x G.vacuum u step c b i o ∧
    other (P (ball c b)) x G.vacuum y = outsideValue P x G.vacuum u step c b i o := by
  obtain ⟨v,hv⟩ := values h hΩ hx ho g hs
  let F := front P x G.vacuum c b i o
  let R := rear P x G.vacuum c b i o
  have he : Cap.Window u (ball c b) :=
    ⟨isOpen_ball,(ball_subset_ball g.cuts.upper.le).trans g.room,Circles.ball c g.target.positive⟩
  have hl : Series P x G.vacuum u step (ball c b) (ring c i o) v := by
    filter_upwards [hv] with n hn
    obtain ⟨ι,h₁,h₂,D,f,w,hw⟩ := hn
    exact ⟨ι,h₁,h₂,D,_,w.trimmed,hw.symm⟩
  have hm : Surface.Sequence P x G.vacuum u step (ball c b) (fun n => F+v n) := by
    filter_upwards [hv] with n hn
    obtain ⟨ι,h₁,h₂,D,f,w,hw⟩ := hn
    unfold F
    rw [← hw,← w.formula.1]
    exact w.mesh.sample w.disk
  have hy := converge h he hb hm
  have hz := limit h he.circles (Plan.of_budget (Reading.Detects.placed h.actual h.scale) hs hb _) hl
  refine ⟨tendsto_nhds_unique hy (hz.const_add F),?_⟩
  have hu := (hy.sub_const (Corner.Mix.reading (P (ball c b)) x G.vacuum)).add_const
    (Corner.Mix.reading (P (ball c b)).commutant x G.vacuum)
  apply tendsto_nhds_unique_of_eventuallyEq hu (hz.const_add R)
  filter_upwards [hv] with n hn
  obtain ⟨ι,h₁,h₂,D,f,w,hw⟩ := hn
  change other (P (ball c b)) x G.vacuum (F+v n) = R+v n
  rw [← hw]
  unfold F R
  rw [← w.formula.1,w.formula.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
