module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Output
public import UniqueCFT.Conformal.FiniteChain.Result
import Mathlib.Tactic.Linarith

/-! A comparison of two finite partner readings transfers without a
limit at the common base. It suffices to bound a nested difference:
enlarge the first partner by a record and restrict the second one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology ENNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {Ω : H} {B C P Q : VonNeumannAlgebra H} {K : ℝ}

theorem output_mono {d : ℕ} [NeZero d]
    (u : unitary (Space (Fin d) H →L[ℂ] Space (Fin d) H))
    (hΩ : ‖Ω‖ = 1) (hpq : P ≤ Q) : output u Ω P ≤ output u Ω Q :=
  (ancilla_factor d hΩ).mutual_mono
    (show ‖motion u (put (0 : Fin d) Ω)‖ = 1 by rw [LinearIsometryEquiv.norm_map,put_norm,hΩ])
    (lift_mono _ hpq) (apart_ancilla _ _).symm

theorem output_gain {d : ℕ} [NeZero d]
    {u : unitary (Space (Fin d) H →L[ℂ] Space (Fin d) H)} (hu : u.val ∈ ampli (Fin d) A)
    (hΩ : ‖Ω‖ = 1) (ha : Factor A) (hqa : Apart Q A)
    (hbq : B ≤ Q) (hpc : P ≤ C) (hpq : P ≤ Q) :
    output u Ω B - output u Ω C ≤ mutualInfo Ω A Q - mutualInfo Ω A P := by
  refine (sub_le_sub (output_mono u hΩ hbq) (output_mono u hΩ hpc)).trans ?_
  exact channel_gain_le 0 hΩ (finiteChain (by rw [put_norm,hΩ])) ha hpq hqa hu

variable {R S : ∀ i, VonNeumannAlgebra (E i)} {X : Ultra.sections E}

theorem Local.charge_transfer {n : ι → ℕ} (hn : Tendsto n U atTop)
    (h : Local J A D) (hx : ∀ i, ‖X.val i‖ = 1) (hΩ : ‖Ω‖ = 1)
    (he : Ultra.vector U X = J Ω) (hr : Matches J B R) (hs : Matches J C S)
    (hb : Apart B A) (hc : Apart C A)
    (hk : ∀ᶠ i in U, ∃ L T : VonNeumannAlgebra (E i), Factor (D i) ∧ Apart T (D i) ∧
      R i ≤ T ∧ L ≤ S i ∧ L ≤ T ∧ mutualInfo (X.val i) (D i) T - mutualInfo (X.val i) (D i) L ≤ K)
    (P : VonNeumannAlgebra H) :
    chargeAt Ω P B A ≤ chargeAt Ω P C A + ENNReal.ofReal K := by
  refine chargeAt_le fun F hf hF => ?_
  obtain ⟨d,hd,⟨e⟩⟩ := id hf
  let _ : NeZero d := ⟨hd⟩
  obtain ⟨u,hu,ht⟩ := h.output_limit hn hx hΩ he e hF
  have hd' : mutualInfo Ω F B - mutualInfo Ω F C ≤ K := by
    refine le_of_tendsto ((ht B R hr (hb.mono le_rfl hF)).sub
      (ht C S hs (hc.mono le_rfl hF))) ?_
    filter_upwards [hk] with i hi
    obtain ⟨L,T,hD,hT,h₁,h₂,h₃,h₄⟩ := hi
    exact (output_gain (hu i) (hx i) hD hT h₁ h₂ h₃).trans h₄
  refine le_trans ?_ (add_le_add (change_le hf hF Ω P C) le_rfl)
  unfold change
  exact (ENNReal.ofReal_le_ofReal (by linarith only [hd'] :
    mutualInfo Ω F B - mutualInfo Ω F P ≤ mutualInfo Ω F C - mutualInfo Ω F P + K)).trans
      ENNReal.ofReal_add_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
