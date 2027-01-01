module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Equation

/-! Translate the exact finite equations to a moving center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement

open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}

variable (h : Point l g y R j p q Z D x)
    (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

local notation "H" => field hκ hz Y R j y x n
local notation "G" => row F R j y x n
local notation "U" => force hc hκ hz Y F R j y x n
local notation "S₁" => S ∘ j


omit [Nonempty A] in
theorem eq_defect {p q : Letters A} (hp : Lower p κ) (hq : Lower q κ)
    (he : p = q) (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (s : ℕ) :
    Polynomial.defect hc hκ hp s = Polynomial.defect hc hκ hq s := by
  subst q
  rfl

include h z

theorem symmetric (B : ℝ) : ∀ᶠ s in slice l y B, Update.Invariant β (H s) := by
  filter_upwards [h.interior B,(Residual.time_limit l y B).eventually
    (h.tends.eventually (Polynomial.Series.equations z n))] with s h₁ h₂
  exact (h₂ (x s.1) (y s.1^8)).1 _ h₁.upper.le

theorem reverse [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] (hq : ∀ s, Lower (q s) κ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Stream.rowError hc hκ hq (S := S₁) H G s = (U s).2 := by
  filter_upwards [h.interior B,h.letters B hB,(Residual.time_limit l y B).eventually
    (h.tends.eventually (Polynomial.Series.equations z n))] with s h₁ h₂ h₃
  rw [Stream.rowError,eq_defect _ (hz (j s.1) (slot R j s)) h₂,Stream.pair,row,row,h₁.step]
  exact (h₃ (x s.1) (y s.1^8)).2.1 _ h₁.upper

theorem center (hn : 0 < n) :
    ∀ᶠ s in l, Reverse.center D hN (hs (j s)) (G (s,0)) =
      D.read (p (s,0)) - D.read (q (s,0)) := by
  filter_upwards [h.signal,h.tends.eventually (Polynomial.Series.equations z n)] with s hs' he
  have h₀ : slot R j (s,0) = R (j s) := by simp [slot]
  rw [row,h₀,← hs']
  exact (he (x s) (y s^8)).2.2 hn

theorem identify (n : ℕ) :
    ∀ᶠ s in l, row F R j y x n (s,0) =
      ∑ i ∈ range n, Jet.row R F (j s) i (D.read (p (s,0)) - D.read (q (s,0))) := by
  filter_upwards [h.signal] with s hs'
  have h₀ : slot R j (s,0) = R (j s) := by simp [slot]
  rw [row,h₀,← hs']
  exact Polynomial.Series.identify z n (j s) (x s) (y s^8) (R (j s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement
end
