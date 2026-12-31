module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Estimate
import Mathlib.Tactic.Positivity

/-! Supply the homogeneous input to the following degree. The row
uses time i+1 while the associated field is read at time i. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

variable (h : Stage l R β hc hκ hq hh D hN hs w r n (forcing hκ hq hc Y F n))
    (hb : ∀ s, Built hc hκ (hq s) u (w s) (Y s) (F s))

namespace Stage

include h hb

theorem equations :
    ∀ᶠ s in l, ∀ x,
      (∀ i ≤ 2*R s, Update.Invariant β (layers hκ (hq s) (Y s x) n i) ∧
        Physical.Centered (Y s x n i)) ∧
      (∀ i < 2*R s, Interior.defect hc hκ (hq s) (F s x n) (layers hκ (hq s) (Y s x) n) i =
        (source hc hκ (hq s) (Y s x) (F s x) n i).2) ∧
      Reverse.center D hN (hs s) (F s x n (R s)) = if n = 0 then x else 0 := by
  obtain ⟨j,t,_,h⟩ := h
  obtain ⟨d,_,e,_,h⟩ := h 2 le_rfl
  obtain ⟨g,_,B,_,C₁,_,C₂,_,C₃,_,h⟩ := h 1 one_pos
  filter_upwards [h] with s hs' x
  obtain ⟨ht,ht'⟩ := hs'
  have hp : Local β hc hκ (hq s) D hN (hs s) (hh s) (R s) ht (w s) 2 j t d g r
      C₁ C₂ C₃ B e (Y s) (F s) n := ht'
  exact ⟨fun i hi => ⟨hp.invariant (hb s) x i hi,hp.centered (hb s) x i hi⟩,
    hp.step (hb s) x,hp.calibrated (hb s) x⟩

theorem tame : Tame l R q (following q) (input hκ hq Y F n) := by
  obtain ⟨j,t,hj,hb'⟩ := h.backward hb
  refine ⟨j,t,hj,fun k hk => ?_⟩
  obtain ⟨d,hd,hf⟩ := h.forward hb k hk
  refine ⟨d/2,half_pos hd,fun γ hγ => ?_⟩
  obtain ⟨B,hB,hb'⟩ := hb' γ hγ (maximum (u n)) (maximum_pos _)
  obtain ⟨C,hC,hf⟩ := hf γ hγ (maximum (u n)) (maximum_pos _)
  have hp := Source.factor_pos hd
  refine ⟨Source.factor d*C+B*exp γ,by positivity,?_⟩
  filter_upwards [hb',hf] with s hb' hf x hx i hi
  have h₀ := (hf x (factor_le _ _ hx) i hi.le).canonical
    (positive (hq s i) hκ) (by omega) hd
  have h₁ := hb' x (factor_le _ _ hx) (i+1) hi
  rw [add_mul]
  refine ⟨h₀.mono (by omega) le_rfl ?_,
    h₁.mono (mul_pos hB (discount_pos _ _)).le le_rfl le_rfl ?_⟩
  · rw [← mul_assoc]
    exact le_add_of_nonneg_right (mul_pos (mul_pos hB (Real.exp_pos _)) (discount_pos _ _)).le
  refine (mul_le_mul_of_nonneg_left (next_weight hγ.le i (R s)) hB.le).trans ?_
  rw [← mul_assoc]
  exact le_add_of_nonneg_left (mul_pos (mul_pos hp hC) (discount_pos _ _)).le

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
