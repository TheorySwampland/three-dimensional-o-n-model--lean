module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Third
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the packet estimate on the contracted chart, returning the exact original net with the same vacuum and the same observing algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit

open Set Metric Filter
open Refined.Dyadic (Supports)
open scoped Pointwise Topology Classical

variable {a t s C : ℝ} {n : ℕ} {z p : ℂ}
    {N A L : Set ℂ} {K : Finset (ℂ × ℝ)}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth)
open Refined.Surface (State)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {y : H} {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}

local notation "W" => placed (planeNet G.net) s

theorem place (M : Set ℂ → VonNeumannAlgebra H) (s : ℝ) (E : Set ℂ) :
    placed M (3*s) (third • E) = placed M s E := by
  change M ((3*s) • third • E) = M (s • E)
  rw [← mul_smul,show 3*s*third = s by unfold third; ring]

def amount (C a : ℝ) := C * (1/(third*a))^2 * Log.loss (third*a) 30

theorem nonnegative (hC : 0 ≤ C) (a : ℝ) : 0 ≤ amount C a := by
  unfold amount Log.loss
  positivity

def Program (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (n : ℕ) (C a : ℝ) : Prop :=
  ∀ {K : Finset (ℂ × ℝ)} {N A L : Set ℂ} {B : VonNeumannAlgebra H},
    Supports K a 12 n N A L → Packet.Shape K a N A L →
    (∀ z ∈ A, ‖z‖ ≤ 3) → (∀ z ∈ A, M (ball z (100*a)) ≤ B) →
    Growth B Ω (M N) (M L) (M A) (amount C a) 30

theorem price [TopologicalSpace.SeparableSpace H] (m : State G y s) (hr : Read.Dyadic.Regional G)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), Program W G.vacuum n C a := by
  have hs : 0 < 3*s := mul_pos (by norm_num) m.scale
  obtain ⟨ε,C,hε,hC,hg⟩ := Packet.uniform (m.net.placed hs)
    ((Read.Dyadic.detects m.net m.circles hr).placed hs) n
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with a ha he hu K N A L B hk hh hb hw
  change 0 < a at ha
  change a < ε at he
  change a < 1 at hu
  obtain ⟨hf,hf'⟩ := family hk
  have hl := bound hb
  have hi := mul_le_of_le_one_left ha.le upper
  have h₁ := hg (p := 0) (V := B) ⟨mul_pos pos ha,hi.trans_lt he⟩ (hi.trans hu.le)
    le_rfl (by norm_num) hf hf' (shape hh hk)
    (fun z hz => by rw [dist_zero_right]; exact hl z hz)
    (fun z hz => (hl _ hz).trans one_le_two) (by
      rintro _ ⟨z,hz,rfl⟩
      rw [← ball_eq,place]
      exact hw _ hz)
  rw [place,place,place] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit
end
