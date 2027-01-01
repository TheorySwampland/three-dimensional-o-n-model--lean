module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer both residual estimates to the genuine optical variation on the same
frame. The hypothesis on the zeroth order estimate uses the larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}

theorem Stage.transfer {Q : Pricing F.ν (enlarged B)} (s : Stage F Q w D E m A C X n)
    (hk : 1 ≤ K) (hr : Recovery n C K L)
    (he : Ward.Estimate F w (enlarged B) E m (K/E)) :
    Estimate F w B D E m (L/D) := by
  have hd : 2 ≤ D := by linarith only [s.bound]
  have hp : 0 < D := by linarith only [hd]
  have hE : D ≤ E := by linarith only [s.space,hp]
  have hb := div_le_div_of_nonneg_left (zero_le_one.trans hk)
    (pow_pos hp 100) s.growth
  constructor
  · intro W ω g h o ho
    have hy := s.bench h
    have ht := parallel Q.free h.smooth h.compact h.regular.optical h.direction_smooth
    exact hy.extract (Y := unmarked F w o) (W := W) (c := g) rfl rfl hd s.absorb hr
      (ht.plain Q.free s.first.ready.smooth s.scalar h.regular.optical.continuous
        h.direction_smooth.continuous w o)
      (fun t ht => (he.plain _ _ (s.line h t ht) o (ho.trans hE)).trans hb)
      (hy.unmarkedJet s.first s.range s.size ho)
  intro W ω g h i
  have hy := s.bench h
  have ht := parallel Q.free h.smooth h.compact h.regular.optical h.direction_smooth
  exact hy.extract (Y := central F w i) (W := W) (c := g) rfl rfl hd s.absorb hr
    (ht.center Q.free s.first.ready.smooth s.scalar h.regular.optical.continuous
      h.direction_smooth.continuous w i)
    (fun t ht => (he.center _ _ (s.line h t ht) i).trans hb)
    (hy.centralJet s.first s.second s.inner s.gate s.range s.size i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
