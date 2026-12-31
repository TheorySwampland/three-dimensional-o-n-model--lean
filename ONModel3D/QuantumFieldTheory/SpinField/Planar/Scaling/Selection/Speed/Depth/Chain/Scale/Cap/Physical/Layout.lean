module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Presentation
import Mathlib.Tactic.NormNum

/-! Select a single short period before the magnetic trial and
the alphabet. Retain the same inner lists, annulus and error estimates
for all sufficiently large trailing powers of the letter period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite sector_finite)

variable {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

structure Layout (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)) where
  R : Spacing
  small : R.val < 1/4096
  A : ℝ
  protect : 4096 ≤ A
  span : 2 ≤ R.val*A
  C : ℝ
  cost : 0 ≤ C
  M : ℝ
  mass : 0 ≤ M
  δ : ℝ
  positive : δ ∈ Set.Ioo (0:ℝ) (1/100)
  gap : low Q Δ (3+10*δ) = low Q Δ 3
  c : κ → Label (R.val/32) (R.val/16) →₀ ℝ
  d : κ → Outside →₀ ℝ
  a : ℕ
  depth : 0 < a
  wall : Wall hν S p s R e (averaged s.system s.orthogonal e c)
    (averaged s.system s.orthogonal e d) A M C δ (3^a)
  first : First s e u R A (3^a) (averaged s.system s.orthogonal e c)
    (averaged s.system s.orthogonal e d)
  later : ∀ b : ℕ, 1 < b → ∀ᶠ j : ℕ in atTop, 0 < j ∧ ∃ d' : κ → Outside →₀ ℝ,
    Wall hν S p s R e (averaged s.system s.orthogonal e c)
      (averaged s.system s.orthogonal e d') A M C δ (b^j)

variable (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))

theorem layout (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (ht : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Height.Transport.Samples hν hS p Q M m) :
    Nonempty (Layout hν S p s e u) := by
  obtain ⟨R,hR,C,hC,δ,hδ,hgap,h⟩ := averaged_walls hν hS hp hw hQ s ht hs
  obtain ⟨c,M,hM,hb⟩ := h e
  let A := max 4096 (2/R.val)
  have hA : 4096 ≤ A := le_max_left _ _
  have hRA : 2 ≤ R.val*A := (div_le_iff₀' R.property).mp (le_max_right _ _)
  have h₃ : 1 < (3:ℕ) := by norm_num
  obtain ⟨a,ha,d,hd⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt h₃).eventually (hb A hA))).exists
  obtain ⟨f⟩ := hd.first u hR (one_lt_pow₀ h₃ ha.ne')
  exact ⟨⟨R,hR,A,hA,hRA,C,hC,M,hM,δ,hδ,hgap,c,d,a,ha,hd,f,
    fun b h => (eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt h).eventually
      (hb A hA))⟩⟩

variable {s e u} {hν : IsFreeBoundaryState betaChi ν}

theorem Layout.nonempty (l : Layout hν S p s e u) : Nonempty κ := by
  have := fixedEigen_finite s.system s.orthogonal 3
  obtain ⟨z⟩ := l.first.calibrate (stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3))
  exact z.solution.nonempty

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
