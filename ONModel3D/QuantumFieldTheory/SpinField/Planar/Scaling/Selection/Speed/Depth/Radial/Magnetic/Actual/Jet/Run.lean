module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Engine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Move the source of the field forward by one time index and
pay the resulting shift in the exponential weight. -/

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

def Run (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)
    (hh : ∀ i, Homogeneous (q i)) (R : ℕ)
    (ht : ∀ i < 2*R, K.push (q i) = q (i+1))
    (w : Solve q s X) (k j t : ℕ) (d γ r C₁ C₂ C₃ : ℝ)
    (n : ℕ) (v : ℕ → Update.Power.Pair A s) (x : X) :=
  Reverse.Answer hc hκ hq D hN hs hh ht (fun i => summed (q i) (shift v i))
    (fun i => (v i).2) (if n = 0 then x else 0) k j t d γ r C₁ C₂ C₃
    (raw w n v x).1 (raw w n v x).2 ∧
  ∀ i ≤ 2*R, Update.Invariant β (canonical (positive (hq i) hκ) ((raw w n v x).1 i)) ∧
    Physical.Centered ((raw w n v x).1 i)

def overhead (B γ : ℝ) := B * exp γ + B + 1

theorem overhead_pos (h : 0 < B) (γ : ℝ) : 0 < overhead B γ := by unfold overhead; positivity

theorem Works.run (h : Works β hc hκ hq D hN hs hh R ht w k j p t d γ r C₁ C₂ C₃)
    {v : ℕ → Update.Power.Pair A s} {x : X} (hx : ‖x‖ ≤ 1) (hp : 2 ≤ p) (hB : 0 < B)
    (hγ : 0 < γ) (he : 2*d ≤ e)
    (hv : ∀ i < 2*R, Valid β (q (i+1)) (v i).1)
    (hb : ∀ i < 2*R,
      Update.Power.Bound (q (i+1)) (q i) p j t e (B*discount γ (i-R)) (v i)) (n : ℕ) :
    Run β hc hκ hq D hN hs hh R ht w k (2*j) (t+1) d γ r
      (C₁*overhead B γ) (C₂*overhead B γ) (C₃*overhead B γ) n v x := by
  have ho := overhead_pos hB γ
  have h₀ : B ≤ overhead B γ := by unfold overhead; linarith only [mul_pos hB (Real.exp_pos γ)]
  have h₁ : B*exp γ ≤ overhead B γ := by unfold overhead; linarith only [hB]
  have h₂ : 1 ≤ overhead B γ := by unfold overhead; linarith only [hB,mul_pos hB (Real.exp_pos γ)]
  refine h ho he ?_ ?_ ?_
  · intro i hi
    cases i with
    | zero =>
      rw [shift]
      exact Valid.zero.admissible ((zero_decays (by omega : 1 ≤ p)).mono
        le_rfl le_rfl (mul_pos ho (discount_pos _ _)).le)
    | succ i =>
      rw [shift]
      apply (hv i hi).admissible
      refine (hb i hi).field.mono le_rfl le_rfl ?_
      have hg := discount_near hγ.le (i := ((i+1:ℕ):ℤ)-R) (j := (i:ℤ)-R) (by omega)
      refine (mul_le_mul_of_nonneg_left hg hB.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (discount_pos _ _).le
  · intro i hi
    exact ((hb i hi).mono le_rfl le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_right h₀ (discount_pos _ _).le)).row
  split
  · exact hx.trans h₂
  rw [norm_zero]
  exact ho.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
