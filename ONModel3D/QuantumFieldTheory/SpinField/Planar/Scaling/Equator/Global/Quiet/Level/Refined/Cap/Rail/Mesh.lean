module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Slit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed finite mesh suffices for the polynomial growth of
one separated disk against its full exterior partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth)
open Refined.Cell (tile algebra pack)
open Refined.Transverse (Circles pack_single)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {A N S : Set ℂ} {D : ι → Set ℂ} {p c : ℂ} {r b d : ℝ}

local notation "M₀" => planeNet G.net



theorem mesh (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hb : 0 < b) (hd : 0 < d) (he : b+2*d ≤ r)
    (h : Cell.Chart M₀ (ball p b) D) (hg : ∀ i, Circles (frontier (D i)))
    (hf : Cell.Fine (tile (ball p b) D) (d/4))
    (U : Finset (Finset ι)) (i : Finset ι) (hi : i ∉ U) :
    ∃ C : ℝ, 0 ≤ C ∧ Growth (M₀ (ball p r)) G.vacuum (algebra M₀ (ball p b) D U)
      (M₀ (ball p r)).commutant (algebra M₀ (ball p b) D {i}) C 30 := by
  rcases (tile (ball p b) D i).eq_empty_or_nonempty with hu|⟨c,hh⟩
  · have h₁ : algebra M₀ (ball p b) D {i} = M₀ ∅ := by rw [algebra,pack_single,hu]
    refine ⟨0,le_rfl,fun _ _ Y _ _ hx => ?_⟩
    rw [h₁]
    have h₃ := m.planar.locality (show Disjoint (∅ : Set ℂ) ∅ from disjoint_bot_left)
    have h₄ : Apart (M₀ ∅) (M₀ (ball p r)).commutant :=
      (show Apart (M₀ (ball p r)).commutant (M₀ ∅) from anti (m.planar.isotone (empty_subset _))).symm
    have h₅ : Apart (M₀ ∅) (algebra M₀ (ball p b) D U) := m.planar.locality disjoint_bot_left
    refine chargeAt_le fun F hF hL => ?_
    have hv := hF.mutual_le_twice hx (((h₅.symm.join_left h₄.symm).symm).mono hL le_rfl)
    rw [Parity.scalar_entropy hx hF (h₃.mono hL hL),mul_zero] at hv
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr
      (hv.trans (by simpa using mutual_nonneg hx F (algebra M₀ (ball p b) D U))))
  have h₁ : ball c (2*d) ⊆ ball p r := fun z hz => mem_ball.mpr
    (by linarith only [mem_ball.mp hz,mem_ball.mp hh.1,dist_triangle z c p,he])
  have h₂ := Cell.pieces h.open_base h.bounded h.opened
  have h₃ := Transverse.pack_disjoint h hi
  obtain ⟨ht,hw⟩ := Transverse.from_chart h (Circles.ball p hb) hg U c hd
  rw [← ht,show algebra M₀ (ball p b) D {i} = M₀ (tile (ball p b) D i) by rw [algebra,pack_single]]
  exact slit m hc hr isOpen_interior (h₂.opened i)
    (fun _ hz => mem_closedBall.mpr (hf _ _ hz _ hh)) hd
    ((h₃.closure_left (h₂.opened i)).mono_left interior_subset) hw
    (by linarith only [hb,hd,he]) h₁
    (anti (m.planar.isotone ((ball_subset_ball (by linarith only [hd] : d ≤ 2*d)).trans h₁)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
