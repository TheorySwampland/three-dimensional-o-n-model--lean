module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Transport
import Mathlib.Tactic.Positivity

/-! Local estimates and equations for the interpolant at a fixed
degree of the joint solution. -/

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
    {q : ℕ → Letters A} {hq : ∀ i, Lower (q i) κ} {hh : ∀ i, Homogeneous (q i)}
    {hs : N ≤ s} {R : ℕ} {ht : ∀ i < 2*R, K.push (q i) = q (i+1)}
    {Y : X → Field q} {F : X → Law A s} {w : Solve q s X}

def Local (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)
    (hh : ∀ i, Homogeneous (q i)) (R : ℕ)
    (ht : ∀ i < 2*R, K.push (q i) = q (i+1))
    (w : Solve q s X) (k j t : ℕ) (d γ r C₁ C₂ C₃ B e : ℝ)
    (Y : X → Field q) (F : X → Law A s) (n : ℕ) :=
  ∀ x, ‖x‖ ≤ 1 →
    Run β hc hκ hq D hN hs hh R ht w k j t d γ r C₁ C₂ C₃ n
      (source hc hκ hq (Y x) (F x) n) x ∧
    ∀ i < 2*R, Decays (q (i+1)) 2 e (B*discount γ (i-R))
      (source hc hκ hq (Y x) (F x) n i).1

variable (h : Local β hc hκ hq D hN hs hh R ht w k j t d γ r C₁ C₂ C₃ B e Y F n)
    (hb : Built hc hκ hq u w Y F)

namespace Local

include h hb

theorem forward (hk : 2 ≤ k) (hd : 0 < d) (h₁ : 0 < C₁)
    (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Source.Bound (q i) k d (factor (u n) x * (C₁*discount γ (i-R))) (Y x n i) := by
  rw [(hb n x i).1]
  exact assemble_forward _ _ (by omega) hd (mul_pos h₁ (discount_pos _ _)).le
    fun a => (h _ ((u n).small a)).1.1.forward i hi

theorem backward (h₃ : 0 < C₃) (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Reverse.Cost (q i) j t (factor (u n) x * (C₃*discount γ (i-R))) (F x n i) := by
  rw [(hb n x i).2]
  exact assemble_backward _ _ (mul_pos h₃ (discount_pos _ _)).le
    fun a => (h _ ((u n).small a)).1.1.backward i hi

theorem error (hk : 2 ≤ k) (hd : 0 < d) (he : 0 < e) (h₂ : 0 ≤ C₂)
    (hr : 0 ≤ r) (x : X) (i : ℕ) (hi : i < 2*R)
    (hstep : K.push (q i) = q (i+1)) :
    Source.Bound (q (i+1)) k d (factor (u n) x * (C₂*discount γ (-(R:ℤ))*r^i))
      (Y x n (i+1) - (advance (hh i) (positive (hq i) hκ) hstep (Y x n i) +
        summed (q (i+1)) (source hc hκ hq (Y x) (F x) n i).1)) := by
  have hd' := discount_pos γ (-(R:ℤ))
  exact hb.error n i (hh i) hstep he (fun a => (h _ ((u n).small a)).2 i hi)
    (by omega) hd (by positivity) (fun a => (h _ ((u n).small a)).1.1.error i hi) x

theorem invariant (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Update.Invariant β (layers hκ hq (Y x) n i) :=
  hb.invariant n i (fun a => ((h _ ((u n).small a)).1.2 i hi).1) x

theorem centered (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Physical.Centered (Y x n i) :=
  hb.centered n i (fun a => ((h _ ((u n).small a)).1.2 i hi).2) x

theorem step (x : X) (i : ℕ) (hi : i < 2*R) :
    Interior.defect hc hκ hq (F x n) (layers hκ hq (Y x) n) i =
      (source hc hκ hq (Y x) (F x) n i).2 :=
  hb.step n i (fun a => (h _ ((u n).small a)).1.1.step i hi) x

theorem calibrated (x : X) :
    Reverse.center D hN hs (F x n R) = if n = 0 then x else 0 :=
  hb.measured D hN hs n R (fun a => (h _ ((u n).small a)).1.1.measured) x

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
