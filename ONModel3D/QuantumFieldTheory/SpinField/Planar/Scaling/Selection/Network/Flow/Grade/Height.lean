module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Selection

/-! At every requested decay exponent there is a single sector and an inner template working for all sufficiently large lattice powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

open Letter.Packet.Field.Annulus.Symmetry (sector_finite)

theorem Template.nonempty {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v) : Nonempty κ := by
  by_contra hn
  let _ : IsEmpty κ := not_nonempty_iff.mp hn
  obtain ⟨_,_,_,_,h⟩ := s.vacuum_channel (Gain.large p.frame) p.result.control
  have he := h 1 (fun _ => Finset.sum_of_isEmpty _)
  exact one_ne_zero (congrFun he 0)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    {D : ℝ}

theorem height (s : Spectrum Q Δ)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) (hA : 4096 ≤ A)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hβ : 1 < β) (hD : 3 ≤ D) :
    ∃ P : ℝ, D < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (u : OrthonormalBasis (Fin l) ℝ (sector s.system s.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), ∀ᶠ j : ℕ in atTop,
      ∃ d : Fin n → Outside →₀ ℝ, Nonempty (Template s e u y a b A β j c d
        (((β:ℝ)^j)^D / ((β:ℝ)^j)^3)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt D
  let k := m + 20
  let p := (((k+2)*2:ℕ):ℝ)
  have hk : D < (k:ℝ) := hm.trans_le (by exact_mod_cast (Nat.le_add_right m 20))
  have hp : D < p := hk.trans_le (by unfold p; exact_mod_cast (show k ≤ (k+2)*2 by omega))
  let _ := s.system.finite p
  let _ := sector_finite s.system s.orthogonal p
  let e := stdOrthonormalBasis ℝ (low Q Δ p)
  let u := stdOrthonormalBasis ℝ (sector s.system s.orthogonal p)
  refine ⟨p,hp,inferInstance,_,_,e,u,?_⟩
  exact selection s e u y hν hS hf hw hQ hA ha hab hb hβ (by unfold k; omega) hD hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
