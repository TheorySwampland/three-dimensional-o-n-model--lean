module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure

/-!
# The cubic single-mirror classification

The degree filtration supplies its own finite-dimensional levels and
radial adjoint. The harmonic alternatives use only the translated
chart and the singlet pair test. At weight two the three flux columns
are conserved, the residual translation vanishes in all orientations,
and the opposite rotation is reduced to magnetic legs of degree Δ+1.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

variable {T : Level ν z n E} {β : ℝ}

theorem parity (R : Tier.Residual T.act T.upper T.J T.H 4 3) :
    Spin.Parity T.act T.J (Tier.sector T.act T.upper 4 3) := by
  refine ⟨fun i x hx => ⟨R.rotate i x hx.1, Tier.isotype_axis R.law i hx.2⟩,
    fun _ hx => (Tier.mem_sector.mp hx).2.2, ?_, ?_, R.axis_turn, R.face_turn⟩
  · intro x hx ha i hi
    obtain ⟨hu, hp, hs⟩ := Tier.mem_sector.mp hx
    exact R.axis_negative T.heat.positive hu hp hs ha i hi
  · intro x hx ha
    obtain ⟨hu, hp, hs⟩ := Tier.mem_sector.mp hx
    exact R.face_negative T.heat.positive hu hp hs ha
      (by simpa only [Tier.sign, neg_one_smul] using ha.diagonal)

theorem Data.tests (P : Data T c Δ β) : PrimaryTest T c Δ β := by
  constructor
  · intro x d m ha hp hs hd
    obtain ⟨R⟩ := P.residual x d m ha hp hs hd
    exact R.target T.heat.positive x.property hp hs ha
  · intro x d m ha hp hs he hl
    exact Free.pair_factor hl (P.pair x d m ha hp hs he)
  · intro x ha hp hs
    obtain ⟨R⟩ := P.residual x 3 4 ha hp hs le_rfl
    obtain ⟨B, hb⟩ := R.radial
    obtain ⟨F, hF, htest, hdiv⟩ := Spin.tensor (parity R) T.law hb x.property ha hp hs
    refine .inr ⟨F, hF, htest, P.angular x ha hp hs R F hF htest hdiv ?_⟩
    intro i j k
    obtain ⟨hu, hpr, hspin⟩ := Tier.mem_sector.mp (R.oriented i _ (hF.closed j k))
    exact R.translation T.heat hu hpr hspin

theorem Presents.realizes (h : Presents ν z c Δ β) : Realizes ν z c Δ β := by
  intro n hn Z hd hi u hu _ b hb
  obtain ⟨φ, hφ, E, hE, hm, T, ht, hdata, w, hw⟩ := h n hn Z hd hi
  exact ⟨φ, hφ, E, hE, hm, T, ht, hdata.tests, w, w.property, hw.image,
    tendsto_nhds_unique (hb.comp hφ.tendsto_atTop) (hw.pair hu)⟩

theorem Presents.cubic (R : Presents ν z c Δ β)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : Construction.Displacement.Report.SingleBox ν) (hp : Pressure.Small ν) :
    CubicReduction ν (magneticTests z) c :=
  R.realizes.cubic hν hS h ht (lower_of_singleBox hν hS h ht hs) (hp.pairTest hν hS h ht)

theorem Presents.closedAt (R : Presents ν z c Δ β)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : Construction.Displacement.Report.SingleBox ν) (hp : Pressure.Small ν) :
    ClosedAt ν (magneticTests z) c 3 :=
  closure_of_singleBox hν hS h ht hs (R.cubic hν hS h ht hs hp)

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
