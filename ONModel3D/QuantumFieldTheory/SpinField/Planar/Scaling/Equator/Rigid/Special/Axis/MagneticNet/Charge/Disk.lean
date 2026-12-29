module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual

/-! Localization by the entire exterior of a disk. A single full
patch and fixed observables near each exterior point suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Critical Filter MeasureTheory Set StatisticalMechanics Metric
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le origin localNet Hilbert)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Geometry.Pulse (develop)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)
local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he

theorem localize_disk {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) {L : VonNeumannAlgebra H}
    (hstart : ∃ A : Set ℂ, IsOpen A ∧ (A ∩ (closedBall 0 r)ᶜ).Nonempty ∧ N A ≤ L.commutant)
    (hfixed : ∀ x ∈ (closedBall (0 : ℂ) r)ᶜ,
      ∃ B : Set ℂ, IsOpen B ∧ x ∈ B ∧ Bornology.IsBounded B ∧
        ∀ X ∈ (G).net.alg (develop B), (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L.commutant) :
    L ≤ (G).net.alg (develop (ball 0 R)) := by
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have hp {V : Set ℂ} (hV : IsOpen V) : (G).net.alg (develop V) = N V :=
    (planeNet_open _ hV).symm.trans (g.plane hV)
  have hcomm : N (closedBall 0 r)ᶜ ≤ L.commutant := by
    refine fill_exterior hν hS ha hl hn hu hW ht he hd hcompact hΩ hm hr hstart ?_
    intro x hx
    obtain ⟨B,hB,hxB,hb,hf⟩ := hfixed x hx
    rw [hp hB] at hf
    exact ⟨B,hB,hxB,hb,hf⟩
  have ho := Recovery.Plane.Physical.outer hν hS ha hl hn hu hW ht he
    (A := closedBall (0 : ℂ) r) (B := ball 0 R) isBounded_closedBall isOpen_ball
    (nonempty_ball.mpr (hr.trans hR)) (by
      rw [isClosed_closedBall.closure_eq]
      exact closedBall_subset_ball hR)
  rw [isClosed_closedBall.closure_eq] at ho
  rw [hp isOpen_ball]
  exact L.commutant_commutant.ge.trans ((anti hcomm).trans ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
