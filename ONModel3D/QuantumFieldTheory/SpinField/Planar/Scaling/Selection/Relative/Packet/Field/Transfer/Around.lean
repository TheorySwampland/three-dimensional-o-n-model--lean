module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Paired
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Matrix

/-! The internal signed permutation is tested with identity spatial
action. The entire table transforms, so summing the permuted first
letter gives covariance of the two retained bits. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart (Tight Regular boxUnit box_factor)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation UniqueCFT.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {A : Type} [Fintype A] {P Q : Reader A}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Meet.Restart (sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3 bits)

private theorem rotate_raw (hS : IsRawField S) (a : Spacing)
    (s : Recovery.Letter.Restart.Symmetry.Spin) (σ : Ω) (b : ℝ) :
    b • S a (rotateConfig (spin s).symm σ) = Omit.transform (1,s) (b • S a σ) := by
  have hm (x : Piece.Position) : (point_linear 1).symm x = x := by
    apply (point_linear 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply,point_linear_apply,map_one]
    rfl
  have hv (f : SpinTest 2) (x : Piece.Position) :
      Omit.spatial 1 (Omit.internal s f) x = spin s (f x) := by
    change spin s (f ((point_linear 1).symm x)) = _
    rw [hm]
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg (fun t : ℝ => b * t)
  apply ((hS a).2 (rotateConfig (spin s).symm σ) f).unique
  refine ((hS a).2 σ (Omit.spatial 1 (Omit.internal s f))).congr_fun ?_
  intro x
  rw [hv,LinearIsometryEquiv.inner_map_eq_flip]
  rfl

private theorem color_rotation (g : Tag.Color) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (hg : g.Acts U) : (spin ⟨g.perm,g.negative⟩).symm = U := by
  ext v j
  change (spin (⟨g.perm,g.negative⟩)).symm v j = U v j
  erw [hg]
  change (Color.action g.perm (fun i => !g.negative i)).symm v j = g.value j (v (g.perm j))
  erw [Color.action_symm_apply g.perm (fun i => !g.negative i) v j]
  unfold Color.coeff Tag.Color.value
  cases h : g.negative j <;> simp [direction,h] <;> rfl

variable {P Q : Reader (A × Tag.Bits)} {ρ : Group3 →* Equiv.Perm A}

theorem aligned (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hP : Windowed P) (hp : ∀ g ω a,
      (P.law (Omit.transform g ω)).mass ((bits ρ g).symm a) = (P.law ω).mass a) (L : ℕ) :
    Tag.Aligned L (sensor hP.tight hS (boxUnit hν) L).read := by
  have ht := hP.repeated hS hν L
  constructor
  · intro i b
    simp only [Tag.marginal]
    apply continuous_finsetSum
    intro a _
    simp only [Meet.Restart.sensor,box_factor]
    exact (hP.regular.read i (a,b)).comp (Sphere.Wall.continuous_sample ν hS L)
  · exact fun σ i => congrArg Tag.marginal (ht σ i)
  intro g U hg σ i
  let s : Recovery.Letter.Restart.Symmetry.Spin := ⟨g.perm,g.negative⟩
  let w : Group3 := (1,s)
  intro b
  simp only [Tag.marginal]
  rw [← Equiv.sum_comp (ρ w).symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let ω := Sphere.sample ν S L σ
  have hr : Sphere.sample ν S L (rotateConfig U σ) = Omit.transform w ω := by
    rw [← color_rotation g U hg]
    exact rotate_raw hS _ _ _ _
  have hw : site w.1 i = i := by simp [w]
  have hh := hp w (ω.comp (Reference.translate (site w.1 i))) (a,b)
  rw [Symmetry.commute,hw] at hh
  have hh' := congrArg (fun ω => (P.sensor.read ω i).mass
    ((bits ρ w).symm (a,b))) hr
  simp only [Meet.Restart.sensor,box_factor]
  exact hh'.trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Transfer
