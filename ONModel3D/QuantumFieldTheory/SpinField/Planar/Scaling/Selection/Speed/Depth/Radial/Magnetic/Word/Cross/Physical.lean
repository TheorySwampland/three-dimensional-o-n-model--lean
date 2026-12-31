module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Bound

/-! A single physical screen supplies all gaps simultaneously.
It retains the true update depth and the same initial measure as
the stationary experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}

open Moment (size size_nonneg)
open Insertion (crop crop_supported)


open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)

open Module MvPowerSeries
open Profile (Realizes scalar)
open Letter.Center (reading)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction testNorm)
variable {r : ℕ} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}

local notation "R" => MvPowerSeries (Fin r) ℝ


variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)

open Exterior (piece link retained multiplier piece_mul all_retained)
open WordJet.Shield (weight)


open Recovery.Layer.Band.Tree (combine)
open StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {D k L N R₀ : ℕ}

open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open WordJet.Shield (mix)
open Exterior (fee retained_bound)

open Recovery.Layer.Band.Tree (extent power)
open Meet.Terminal (rule)
open NonGaussian
open Meet.Restart.Tagged (Visits)

def margin (C c : ℝ) (k L : ℕ) :=
  4*(2*(C*(1+(L:ℝ))^2 * Real.exp (-(c*(gap k L:ℝ)))))

def reports (v : Model Q Δ m A) (b : Law A) (t L : ℕ) :=
  Ring.hide b (L/2) (power (rule v.interior) t)

def Screen (v : Model Q Δ m A) (C c : ℝ) :=
  ∀ (t k L N : ℕ), 17 ≤ gap k L → ∀ (hL : L ≤ N) (b : Law A) (i : Fin (k+1)),
    mix univ (reduced (reports v b t L) v.q.toMeasure (low L i) (high_le L i) hL)
      label exchange (margin C c k L)

theorem screen {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
        {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {η : ℝ},
        η ≤ δ → Visits ν η v.interior v.q → Screen v C c := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := reduced_mix hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ Q Δ m v η hη hv t k L N hn hL b i T hT G hG
  have he : ((high L i:ℕ):ℝ) - low L i = (gap k L:ℝ) := by
    rw [high,Nat.cast_add,add_sub_cancel_left]
  have hm := h v.interior v.q hη hv t (L/2) (low L i) (high L i) L N (low_le ..)
    (hn.trans (Nat.le_add_left ..)) (Nat.le_add_right ..) (high_le ..) hL b
  refine (hm T hT G hG).trans (mul_le_mul_of_nonneg_left ?_ hT)
  rw [margin,he]
  have hs : (high L i:ℝ) ≤ L := Nat.cast_le.mpr (high_le ..)
  gcongr

include hr ha hk in
theorem paid {C c : ℝ} (hC : 0 < C) (hs : Screen v C c) (hₖ : k ≤ M) :
    ∃ B ≥ (0:ℝ), ∃ d : ℕ, ∀ (t D L N : ℕ) (P : Place D L N (extent m t))
      (b : Law A) (hL : L ≤ N), 17 ≤ gap k L →
      2 * Nat.sqrt D ≤ gap k L * width (extent m t) →
      ∀ m₀ H : Full A A (extent m t) L N → ℝ,
      (∀ x, |m₀ x| ≤ 1) → (∀ x, |H x| ≤ 1) → Inner (L/2) m₀ → Outer L H →
      ∀ T > (0:ℝ), |PowerSeries.coeff k (determinant
        (actual (reports v b t L) v.q.toMeasure hL) Prod.fst (multiplier a ρ D ∘ P.view)
        m₀ H)| ≤ 2^(k+1) * (T*margin C c k L + 2*(2*(B * stageWeight d D))/T) := by
  obtain ⟨B,hB,d,h⟩ := retained_bound hr ha (M := k) (fun i j hj => hk i j (hj.trans hₖ)) 4
  refine ⟨B,hB,d,?_⟩
  intro t D L N P b hL hg hh m₀ H hm hH hi ho T hT
  exact deletion hr ha P (reports v b t L) hL hh hm hH hi ho (hs t k L N hg hL b)
    (h D) hT (by unfold margin; positivity) (mul_nonneg hB (weight_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
