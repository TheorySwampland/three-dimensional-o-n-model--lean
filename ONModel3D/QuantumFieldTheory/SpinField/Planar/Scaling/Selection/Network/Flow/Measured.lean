module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Configure
import Mathlib.Analysis.SpecificLimits.Basic

/-! The period equations and the magnetic response at any measured cluster. The three coordinate bases may be fixed before the long ratio is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical NonGaussian MeasureTheory Filter
open Eliminate (low Label)
open Equator.Rigid (Measured)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite fixedEigen fixedEigen_finite)
open Mobius.Table (Outside)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {β : ℕ}

theorem Frame.tuning {κ : Type} (F : Frame κ) :
    ∃ N : Tuning κ, N.finer ≠ 0 ∧ F.Soft N := by
  have ht : Tendsto (fun m : ℕ => F.protect^2 * (F.period^m)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt F.period_gt)).const_mul (F.protect^2)
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const one_pos).exists
  refine ⟨⟨0,0,0,1,0,0,0,m,0,0⟩,one_ne_zero,?_⟩
  change F.protect^2 * (F.period^m)⁻¹ < (F.period^0)⁻¹
  rwa [pow_zero,inv_one]

/-- Existence with prescribed bases, wall radius, protection and letter ratio. -/
theorem Spectrum.solve {κ ι : Type} [Fintype κ] [Fintype ι] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r : ℕ}
    [FiniteDimensional ℝ (low Q Δ 44)] (s : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hR : R.val < 1/4096)
    (hA : 4096 ≤ A) (hβ : 1 < β) :
    ∃ (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (d : κ → Outside →₀ ℝ) (F : Frame κ)
      (N : Tuning κ), F.period = β ∧ F.protect = A ∧ Nonempty (Result s e u y c d F N) := by
  obtain ⟨c,hc⟩ := s.prepare e hν hS hp hQ hR
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hβ).eventually (hc.ready hν hS hp hw hQ hA)
  obtain ⟨j,hj,d,hd,hb⟩ := ((eventually_gt_atTop 0).and ht).exists
  obtain ⟨C,hC,hb'⟩ := hb.exists
  have hβ' : 1 < (β:ℝ) := by exact_mod_cast hβ
  have hB : (β:ℝ)^j = ((β^j : ℕ) : ℝ) := (Nat.cast_pow _ _).symm
  let z := configure Δ A c d hβ' hj.ne' hC
  obtain ⟨l,hl⟩ := (hd.result u y hβ' hj.ne' hB hC hb').exists
  obtain ⟨N,hn,hs⟩ := (z.frame l 0 le_rfl).tuning
  obtain ⟨K,hK,h⟩ := (hl N hn hs).exists
  exact ⟨c,d,z.frame l K hK,N,rfl,rfl,h⟩

/-- At every measured cluster there is a reference sheet and a solvable
response. Its period data are retained even for a zero-dimensional
invariant energy-three space. -/
theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hR : R.val < 1/4096)
    (hA : 4096 ≤ A) (hβ : 1 < β) :
    ∃ (n m r : ℕ) (F : Frame (Fin n)) (N : Tuning (Fin n)) (o : F.Tables) (V : Family → ℝ),
      F.period = β ∧ F.protect = A ∧ ∃ t : F.Solvable (Fin m) N r o V, Nonempty t.PeriodData := by
  let s := Spectrum.measured hν hS hp hw hQ
  let d := Equator.Law.dimension p Q
  have := s.system.finite 44
  have := sector_finite s.system s.orthogonal 44
  have := fixedEigen_finite s.system s.orthogonal 3
  let e := stdOrthonormalBasis ℝ (low Q d 44)
  let u := stdOrthonormalBasis ℝ (sector s.system s.orthogonal 44)
  let y := stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3)
  obtain ⟨_,_,F,_,hF,hA',⟨z⟩⟩ := s.solve e u y hν hS hp hw hQ hR hA hβ
  exact ⟨_,_,_,F,_,_,_,hF,hA',z.solution,⟨z.data⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
