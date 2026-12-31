module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Bridge
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Input

/-! The fixed reference width is chosen by the orbit argument. At its
terminal mesh the same exterior dipole supplies the positive denominator
and the signed detector estimates, including first lattice differences. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far

open Filter Synchronous Projection
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {N J R : ℕ → ℕ} {F : ℕ → Frame} {t : ℕ} {ρ c C : ℝ}

theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hN : ∀ i, 0 < N i) (hn : Tendsto N atTop atTop)
    (hρ : 0 < ρ) (hr : ρ ≤ 95/32) (hJ : Tendsto J atTop atTop)
    (href : Orbit.Reference (fun i => Orbit.profile ν hS f hN i t)
      J (t+1) ((2:ℝ)^ρ) c C)
    (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f (mesh N J) Q)
    (hR : ∀ i, R i = 4 * N i)
    (hY : ∀ i, (F i).Y = window ν hS f (h.pos i))
    (hH : ∀ i, (F i).H = cov ν (Orbit.reading ν hS f hN i t) (F i).Y) :
    ∃ d A : ℝ, Line.Detector ν N J (fun i => Orbit.reading ν hS f hN i t) F d A ∧
      Signal betaChi F R J ((2:ℝ)^ρ) := by
  have hi (i : ℕ) : 0 < 2^t * N i := Nat.mul_pos (by positivity) (hN i)
  let U i := Orbit.window ν hS f (hi i)
  have hc (i : ℕ) : E ν (U i) = 0 := by
    rw [E_apply]
    exact Orbit.window_mean ν hS f (hi i)
  have ha (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
      ∃ M > (0:ℝ), Compact.Input ν p (mesh N J) (rebase N (fun _ => t)) U ρ M :=
    Orbit.reference_input hν hS hf hN hn hρ.le hr hJ href (i := id) (tendsto_id.mono_left hp)
  obtain ⟨d,hd,hl⟩ := lower (F := F) (U := U) hν hS hf hQ h hρ (hr.trans_lt (by norm_num)) ha
    (.of_forall fun i => Orbit.window_scalar ν hS f (hi i))
    (.of_forall hc)
    (.of_forall fun i => Orbit.window_positive ν hS f (hi i)) hY hH
  obtain ⟨A,hA⟩ := detector (F := F) (U := U) hν hS hf hn h.pos hY hd hl
  exact ⟨d,A,hA,signal hν hS f hJ (U := U) href hR h.pos hY hA⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far
