module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Calibration
import Mathlib.Tactic.Positivity

/-! Potential data on two letter chains. Calibration is required
separately on each side. Only the increment of their difference
requires a comparison between chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Finset MeasureTheory Reference
open Selection.Meet (window)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Feedback (summed)
open Tier (average Symmetric)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {β : Group3 →* Equiv.Perm A}

def family (β : Group3 →* Equiv.Perm A) (f : ℕ → ℤ → ∀ r, Word A r → ℝ)
    (n : ℕ) (j : ℤ) := average β (f n j)

def Along (l : Filter ℕ) (w : ℕ → ℝ) (P : ℕ → ℤ → Prop) :=
  ∀ B : ℝ, ∀ᶠ n in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*Meet.window w n → P n j

structure Side (β : Group3 →* Equiv.Perm A) (l : Filter ℕ) (w : ℕ → ℝ)
    (p : ℕ → ℤ → Letters A) (f : ℕ → ℤ → ∀ r, Word A r → ℝ) : Prop where
  homogeneous : ∀ᶠ n in l, ∀ j, Homogeneous (p n j)
  decays : ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    Along l w (fun n j => Symmetric β (p n j) ∧ Decays (p n j) (2*k) d D (f n j))
  calibrated : ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    Along l w (fun n j => Relative.Calibrated (p n j) k d D (family β f n j))

def Start (β : Group3 →* Equiv.Perm A) (q : Letters A) (v : ∀ r, Word A r → ℝ)
    (k : ℕ) (d D : ℝ) : Prop :=
  ∀ hh : Homogeneous q, ∃ z : ∀ r, Word A r → ℝ,
    Admissible β q (2*k) d D z ∧ Couple.Shifts hh (2*k) d 0 (summed q v - summed q z)

variable [Nonempty A]

def Step (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (q q' : Letters A)
    (v v' : ∀ r, Word A r → ℝ) (k n : ℕ) (d D b B : ℝ) : Prop :=
  ∀ (hh : Homogeneous q) (hh' : Homogeneous q') (hq : ∀ S z, 0 < entries q S z)
    (hpush : K.push q = q'), ∃ z : ∀ r, Word A r → ℝ,
    Admissible β q' (2*n) d D z ∧
    Couple.Shifts hh' (2*(2*k)) b B
      (summed q' v' - (advance hh hq hpush (summed q v) + summed q' z))

def contrast (p q : ℕ → ℤ → Letters A) (F G : ℕ → ℤ → ∀ r, Word A r → ℝ) (n : ℕ) (j : ℤ) :=
  Relative.variation (p n j) (q n j) (F n j) (G n j)

def Increment (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (l : Filter ℕ) (w : ℕ → ℝ) (p q : ℕ → ℤ → Letters A)
    (F G : ℕ → ℤ → ∀ r, Word A r → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ J : ℕ, 1 ≤ J ∧
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ a : ℕ,
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), Along l w fun n j =>
      ∀ y : ℝ, 0 < y → y ≤ δ → distance (2*J) a (p n j) (q n j) ≤ y →
      Step β K (q n j) (q n (j+1)) (contrast p q F G n j) (contrast p q F G n (j+1))
        k r d (C*y^((31:ℝ)/16)) b (y^(-(u:ℝ)))

structure Source (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (l : Filter ℕ) (w : ℕ → ℝ) (p q : ℕ → ℤ → Letters A)
    (f g : ℕ → ℤ → ∀ r, Word A r → ℝ) : Prop where
  left : Side β l w p f
  right : Side β l w q g
  step : Increment β K l w p q (family β f) (family β g)

variable {l : Filter ℕ} {w : ℕ → ℝ} {p q : ℕ → ℤ → Letters A}
    {f g : ℕ → ℤ → ∀ r, Word A r → ℝ} {K : Channel (width m) A}

theorem Source.start (u : Source β K l w p q f g) (hp : ∀ n j S x, 0 < entries (p n j) S x)
    (hq : ∀ n j S x, 0 < entries (q n j) S x) (k : ℕ) (hk : 0 < k) :
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), Along l w fun n j =>
      Start β (q n j) (contrast p q (family β f) (family β g) n j) k d D := by
  obtain ⟨d₁,hd₁,D₁,hD₁,hf⟩ := u.left.decays k hk
  obtain ⟨d₂,hd₂,D₂,hD₂,hg⟩ := u.right.decays k hk
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,6*max D₁ D₂,by positivity,fun B => ?_⟩
  filter_upwards [hf B,hg B] with n hn hn' j hj hh
  obtain ⟨h₀,h₁⟩ := hn j hj
  obtain ⟨h₂,h₃⟩ := hn' j hj
  exact ⟨_,Tier.initial h₀ h₂ hh (hp n j) (hq n j) hk (lt_min hd₁ hd₂)
    (h₁.mono le_rfl (min_le_left _ _) (le_max_left _ _))
    (h₃.mono le_rfl (min_le_right _ _) (le_max_right _ _))⟩

theorem Source.budget (u : Source β K l w p q f g) (k : ℕ) (hk : 0 < k) :
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), Along l w fun n j =>
      Relative.Calibrated (p n j) k d D (family β f n j) ∧
      Relative.Calibrated (q n j) k d D (family β g n j) := by
  obtain ⟨d₁,hd₁,D₁,hD₁,hf⟩ := u.left.calibrated k hk
  obtain ⟨d₂,hd₂,D₂,hD₂,hg⟩ := u.right.calibrated k hk
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,max D₁ D₂,by positivity,fun B => ?_⟩
  filter_upwards [hf B,hg B] with n hn hn' j hj
  exact ⟨(hn j hj).mono (min_le_left _ _) (le_max_left _ _),
    (hn' j hj).mono (min_le_right _ _) (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
