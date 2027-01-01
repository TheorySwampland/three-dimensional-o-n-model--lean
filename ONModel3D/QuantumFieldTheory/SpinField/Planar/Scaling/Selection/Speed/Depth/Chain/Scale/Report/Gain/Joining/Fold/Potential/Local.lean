module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Equation

/-! Solve each positive homogeneous degree in a common finite window, with zero detector readout. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Run layers Solve Law Fields Laws Solvers factor assemble_forward assemble_backward
  factor_pos factor_le tilt fade maximum maximum_pos following Tame input next_weight)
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
    {Y V : X → Actual.Jet.Field q} {F T : X → Law A s} {w₀ w : Solve q s X} {ξ : X}

def LocalStep (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)
    (hh : ∀ i, Homogeneous (q i)) (R : ℕ)
    (ht : ∀ i < 2*R, K.push (q i) = q (i+1))
    (w : Solve q s X) (k j t : ℕ) (d γ r C₁ C₂ C₃ B e : ℝ)
    (Y V : X → Actual.Jet.Field q) (F T : X → Law A s) (n : ℕ) :=
  ∀ x, ‖x‖ ≤ 1 →
    Run β hc hκ hq D hN hs hh R ht w k j t d γ r C₁ C₂ C₃ (n+1)
      (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1)) x ∧
    ∀ i < 2*R, Decays (q (i+1)) 2 e (B*discount γ (i-R))
      (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) i).1

variable (h : LocalStep β hc hκ hq D hN hs hh R ht w k j t d γ r C₁ C₂ C₃ B e Y V F T n)
    (hb : Built hc hκ hq u w ξ Y F V T)
    (hy : Actual.Jet.Built hc hκ hq u w₀ Y F)

namespace LocalStep

include h hb

theorem forward (hk : 2 ≤ k) (hd : 0 < d) (h₁ : 0 < C₁)
    (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Source.Bound (q i) k d (factor (u n) x * (C₁*discount γ (i-R))) (V x (n+1) i) := by
  rw [(hb.next n x i).1]
  exact assemble_forward _ _ (by omega) hd (mul_pos h₁ (discount_pos _ _)).le
    fun a => (h _ ((u n).small a)).1.1.forward i hi

theorem backward (h₃ : 0 < C₃) (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Reverse.Cost (q i) j t (factor (u n) x * (C₃*discount γ (i-R))) (T x (n+1) i) := by
  rw [(hb.next n x i).2]
  exact assemble_backward _ _ (mul_pos h₃ (discount_pos _ _)).le
    fun a => (h _ ((u n).small a)).1.1.backward i hi

include hy in
theorem error [FiniteDimensional ℝ X] (hk : 2 ≤ k) (hd : 0 < d) (he : 0 < e) (h₂ : 0 ≤ C₂)
    (hr : 0 ≤ r) (x : X) (i : ℕ) (hi : i < 2*R)
    (hstep : K.push (q i) = q (i+1)) :
    Source.Bound (q (i+1)) k d (factor (u n) x * (C₂*discount γ (-(R:ℤ))*r^i))
      (V x (n+1) (i+1) - (advance (hh i) (positive (hq i) hκ) hstep (V x (n+1) i) +
        summed (q (i+1)) (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) i).1)) := by
  have hd' := discount_pos γ (-(R:ℤ))
  exact hb.error hy n i (hh i) hstep he (fun a => (h _ ((u n).small a)).2 i hi)
    (by omega) hd (by positivity) (fun a => (h _ ((u n).small a)).1.1.error i hi) x

theorem invariant (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Update.Invariant β (layers hκ hq (V x) (n+1) i) :=
  hb.invariant n i (fun a => ((h _ ((u n).small a)).1.2 i hi).1) x

theorem centered (x : X) (i : ℕ) (hi : i ≤ 2*R) :
    Physical.Centered (V x (n+1) i) :=
  hb.centered n i (fun a => ((h _ ((u n).small a)).1.2 i hi).2) x

include hy in
theorem step [FiniteDimensional ℝ X] (x : X) (i : ℕ) (hi : i < 2*R) :
    Interior.defect hc hκ hq (T x (n+1)) (layers hκ hq (V x) (n+1)) i =
      (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) i).2 :=
  hb.step hy n i (fun a => (h _ ((u n).small a)).1.1.step i hi) x

theorem calibrated (x : X) :
    Reverse.center D hN hs (T x (n+1) R) = 0 :=
  hb.measured n R D hN hs (fun a => (h _ ((u n).small a)).1.1.measured) x

end LocalStep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
