module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! A single alphabet and stationary update accompany the entire
normalized field experiment. The same predictions have the spatial
tail, insertion screen and contraction at each finite moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Critical MeasureTheory NonGaussian Filter Reference Stress
open Meet Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (Cubic advance)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Annulus (within beyond band)
open scoped Classical

structure Model (Q : FieldLaw 2) (Δ : ℝ) (m : ℕ) (A : Type)
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] where
  system : Radial.System Q Δ
  orthogonal : Interaction.OrthogonalLaw (normalizedLaw Q)
  separated : ∀ R : Spacing, Recovery.Separation.Conditional (normalizedLaw Q)
    (within 0 R.val) (beyond 0 R.val) (band 0 R.val)
  wide : 2 < (width m:ℝ)
  K : Channel (width m) A
  omitted : (0 : Site) ∉ K.cell
  interior : Mixing.Interior K
  q : Letters A
  fixed : K.push q = q
  homogeneous : Homogeneous q
  estimates : Estimates fixed
  spatial : SpatialTail (advance homogeneous estimates)
  screen : Insertion.Screen estimates
  U : Cubic Group3 K q
  sites : ∀ g, U.site g = site g.1
  W : Reader A
  a : ℝ
  actual : Realizes (normalizedLaw Q) Δ K q W a
  equivariant : Symmetry.Almost U.letter (normalizedLaw Q) W
  contract : ∀ u, a ≤ u → u < 1/2 →
    Contraction (normalizedLaw Q) u U.letter (G Δ K W)
  damped : ∀ u, a ≤ u → u < 1/2 → ∀ p : ℕ, 2 ≤ p →
    Damped (normalizedLaw Q) u U.letter (G Δ K W) p

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

namespace Model

variable (v : Model Q Δ m A)

def u := (v.a+1/2)/2

theorem room : v.a < v.u := by
  unfold u
  linarith only [v.actual.narrow]

theorem narrow : v.u < 1/2 := by
  unfold u
  linarith only [v.actual.narrow]

def radius : Spacing := ⟨(v.u-v.a)/4,div_pos (sub_pos.mpr v.room) (by norm_num)⟩

theorem margin : v.a + 2*v.radius.val < v.u := by
  change v.a + 2*((v.u-v.a)/4) < v.u
  linarith only [v.room]

include v in
theorem dimension : 2 ≤ width m := by
  have hm : 2 < width m := by exact_mod_cast v.wide
  exact hm.le

end Model

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem assemble (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ)
    (hm : 2 < (width m:ℝ)) {K : Channel (width m) A}
    (ho : (0 : Site) ∉ K.cell) (hi : Mixing.Interior K)
    {q : Letters A} (hk : K.push q = q) (hh : Homogeneous q) (e : Estimates hk)
    (ht : SpatialTail (advance hh e) ∧ Insertion.Screen e)
    (U : Cubic Group3 K q) (hs : ∀ g, U.site g = site g.1)
    {c : Spacing} {W : Reader A} {a : ℝ} (hw : Realizes (Q.map fun ω => c.val • ω) Δ K q W a)
    (he : Symmetry.Almost U.letter (Q.map fun ω => c.val • ω) W)
    (h : ∀ u, a ≤ u → u < 1/2 → Contraction (Q.map fun ω => c.val • ω) u U.letter (G Δ K W))
    (hk' : Small K) :
    ∃ v : Model Q Δ m A, v.K = K ∧ v.q = q ∧ v.W = rebase Q c W ∧ v.U.letter = U.letter := by
  have hx : Interaction.OrthogonalLaw (normalizedLaw Q) :=
    Thermal.Infrared.Wedge.Kernel.scaled_orthogonal (Equator.Rigid.cluster_orthogonal hν hS hQ)
      (gain Q)
  have hy (R : Spacing) : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val) :=
    Annulus.separates hν hS hp hQ ⟨_,s.positive⟩ 0 R.property
  refine ⟨⟨s,hx,hy,hm,K,ho,hi,q,hk,hh,e,ht.1,ht.2,U,hs,_,_,hw.rebase s.positive,
    he.rebase s.positive,fun u hu hu' => (h u hu hu').rebase s.positive,?_⟩,rfl,rfl,rfl,rfl⟩
  exact fun u hu hu' j hj =>
    Damped.rebase s.positive (response s c hu' hi hk' (h u hu hu') j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
