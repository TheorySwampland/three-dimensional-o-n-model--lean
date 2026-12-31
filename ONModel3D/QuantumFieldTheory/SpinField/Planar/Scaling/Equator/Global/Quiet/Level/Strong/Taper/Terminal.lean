module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At short lengths the two tapered parts suffice. Otherwise
start with the central aperture and pay the same end prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt_self)

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem opening
    (q : Lower.Source G τ V) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (g : Vacuum G.vacuum)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (he : Estimates x 𝓜 48 b 1) (hC : 0 ≤ C)
    (hh : Edge.Measures x 𝓜 1000000 b (1/100000) 2 C)
    (hp : p ∈ Chord.small) (hb : 0 < b) (t : ℝ) :
    ∃ a ∈ Ico (0:ℝ) p, p-a ≤ 2000000*b ∧
      score x 𝓜 p t 1 a a ≤ ENNReal.ofReal (3+2*C) := by
  rcases lt_or_ge (2000000*b) p with hw|hw
  · have h : Wide p b := ⟨hp,hb,hw⟩
    exact ⟨_,h.position,by unfold radius; linarith only [hb],central q hr hx g hc he hC hh h⟩
  refine ⟨0,⟨le_rfl,hp.1⟩,by rwa [sub_zero],?_⟩
  simp only [score,shown_zero,left,Hinge.given,chargeAt_self,zero_le]

theorem terminal
    (q : Lower.Source G τ V) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (g : Vacuum G.vacuum)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (he : Estimates x 𝓜 48 b 1) (hC : 0 ≤ C)
    (hh : Edge.Measures x 𝓜 1000000 b (1/100000) 2 C)
    (hb : 0 < b) : Terminal x 𝓜 (3+(5*10^20)*C) := by
  intro p hp s hs t ht
  let m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  obtain ⟨a,ha,hu,hi⟩ := opening q hr hx g hc he hC hh hp hb t
  refine (finish m hr hx hp).trans ((both_sides m hr hx hC hh hp ha hu hs ht.1.le).trans ?_)
  refine (add_le_add hi le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hs' := one_le_pow₀ hs (n := 16)
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [hs',hC,mul_le_mul_of_nonneg_right hs' hC])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
