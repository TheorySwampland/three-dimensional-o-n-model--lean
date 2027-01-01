module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Overlay
import Mathlib.Tactic.Linarith

/-! All matched states have a common finite reading for any two choices of the auxiliary radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

open scoped Classical
local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]
    {u : Cyclic B G.vacuum} {v : Cyclic B.commutant G.vacuum}

def Splits (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ t : ℝ) (c : ℂ)
    (b i o : ℝ) (n : ℕ) (r : ℝ) :=
  Reservoir.Sample M x Ω κ t (ball c b) (ring c i o) n (r - front M x Ω c b i o)

theorem split {n : ℕ} (w : Fixture M y Ω κ c b δ i o (step t n) D l)
    (h : Parity.Tested (algebra M (envelope κ) D) x Ω (wide κ (step t n) D) f)
    (hi : Reading.Inside M (envelope κ) x Ω (ball c b)) :
    Splits M x Ω κ t c b i o n (Reading.value M x Ω κ (step t n) D f (ball c b)) := by
  refine ⟨ι,inferInstance,inferInstance,D,_,trimmed w h,?_⟩
  rw [reading w h hi,add_sub_cancel_left]
  rfl

theorem joint (m : State G y s) (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1)
    (ho : Reading.Ordinary P y G.vacuum κ)
    (g : Pair P κ c b δ i o) (g' : Pair P κ c b δ' i' o')
    (hd : Read.Dyadic.Detects P G.vacuum) (k : Rail.Rings P G.vacuum)
    (hr : Window.Room P (envelope κ) B) (ht : 0 < t)
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    ∃ l : ℕ → ℝ, ∀ᶠ n in atTop, Splits P x G.vacuum κ t c b i o n (l n) ∧
      Splits P x G.vacuum κ t c b i' o' n (l n) := by
  let F n r := Splits P x G.vacuum κ t c b i o n r ∧ Splits P x G.vacuum κ t c b i' o' n r
  refine ⟨fun n => if h : ∃ r, F n r then h.choose else 0,?_⟩
  have hh := (Dyadic.tends ht).mono_right nhdsWithin_le_nhds
  have hI := inside m hΩ hy ho g k hr.inside hx hp
  filter_upwards [hh.eventually_lt_const (half_pos g.step),
    hh.eventually_lt_const (half_pos g'.step),Reservoir.room hr ht] with n h₁ h₂ hn
  obtain ⟨ι,_,_,D,l,w,w'⟩ := overlay m hΩ hy ho g g' (Dyadic.pos ht n)
    (by linarith only [h₁]) (by linarith only [h₂])
  obtain ⟨f,hf⟩ := mesh w.mesh hd hn hr.inside hx hp
  have he : ∃ r, F n r := ⟨_,split w hf hI,split w' hf hI⟩
  rw [dite_eq_left he]
  exact he.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
