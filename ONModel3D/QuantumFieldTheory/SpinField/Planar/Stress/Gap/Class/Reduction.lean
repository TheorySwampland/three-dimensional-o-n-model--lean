module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Alternative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Ward

/-!
# From the two endpoint tests to the cubic mirror conclusion

Assume the flux action has a realization on a degree filtration,
and that its primary sectors carry the residual two-point functions.
A harmonic endpoint is tested by the two-singlet magnetic experiment.
At the spin-two endpoint the interchanged rotational flux is transferred
through finite magnetic splittings.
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

variable {T : Level ν z n E} {b β : ℝ}

/-- The three inputs refer only to a nonzero joint eigenvector
of the specified lattice polarization. -/
structure PrimaryTest (T : Level ν z n E) (c : Part) (Δ β : ℝ) : Prop where
  residual : ∀ (x : T.upper) (d : ℝ) (m : ℕ), Tier.Aligned T.J c (x : E) →
    T.act.Primary d x → T.act.Spin m x → d ≤ 3 → Tier.Target c m (3-d)
  pair : ∀ (x : T.upper) (d : ℝ) (m : ℕ), Tier.Aligned T.J c (x : E) →
    T.act.Primary d x → T.act.Spin m x → Endpoint m d → T.act.laplace x = 0 →
    PairFactor ν z (T.top.left x) (T.top.right x)
      (fun j => twice ⌊(1/2 : ℝ) * n j⌋₊) (PointSource.image (1/2)) (T.H 1 x x)
  spin : ∀ x : T.upper, Tier.Aligned T.J c (x : E) →
    T.act.Primary 3 x → T.act.Spin 4 x →
    Nonempty (Contact ν z Δ β (T.top.right x) c (T.H 1 x x)) ∨
      ∃ F, Spin.Multiplet T.act (Tier.sector T.act T.upper 4 3) F ∧ Spin.test F c = x.val ∧
        Nonempty (Angular ν z Δ β (T.top.right x) T.act (T.H 1) x.val F)

theorem PrimaryTest.empty (R : PrimaryTest T c Δ β) (htower : Tower T)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a)
    (hp : PairTest ν z) (hx : x ∈ T.upper) (hA : Tier.Aligned T.J c x) : False := by
  obtain ⟨B, hb⟩ := htower.radial hν ht hn
  obtain ⟨y, d, m, hy, he, hpr, hs, hd⟩ := T.primary hν ht hn hv h4 ha hb hx hA
  let v : T.upper := ⟨y, hy⟩
  have htarget := R.residual v d m he hpr hs hd
  refine ((T.heat.positive 1 one_pos).pos y he.ne).ne' ?_
  rcases alternative hb T.law hpr he.ne hs htarget hd with ⟨hsmall, hl⟩ | ⟨rfl, rfl⟩
  · have hu : (0 : ℝ) < 1/2 := by norm_num
    exact hp n hn _ _ (T.top.inner v) (T.top.outer v) (T.singlet v) (T.reflected v)
      (T.quiet v) _ _ (PointSource.image_ne hu) (twice_limit hn hu) _
      (R.pair v d m he hpr hs hsmall hl)
  · rcases R.spin v he hpr hs with hcontact | hangular
    · obtain ⟨F⟩ := hcontact
      exact F.zero hν hS h ht hn (T.top.outer v) hv h4 ha
    · obtain ⟨F, hF, htest, ⟨G⟩⟩ := hangular
      exact G.zero hν hS h ht hn (T.top.outer v) hv h4 ha hF htest

/-- A cofinal extraction may depend on the observed height.
The original mirror reading is retained in its two-point form. -/
def Realizes (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (c : Part) (Δ β : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree 3 →
    Z.Invisible ν (magneticTests z) → ∀ u : ℝ, 0 < u → u < 1 → ∀ b : ℝ,
    Tendsto (fun k => mixed ν (Z.X k) (Z.X k) 0 (twice ⌊u * n k⌋₊)) atTop (𝓝 b) →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (T : Level ν z (n ∘ φ) E),
      Nonempty (Tower T) ∧ PrimaryTest T c Δ β ∧
      ∃ x ∈ T.upper, Image T.top T.J (Z.along hφ.tendsto_atTop) x ∧ b = T.H (2*u) x x

theorem Realizes.cubic (R : Realizes ν z c Δ β)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hv : LowerVacuum ν (magneticTests z)) (hp : PairTest ν z) :
    CubicReduction ν (magneticTests z) c := by
  obtain ⟨a, ha, h4, _⟩ := fourthAndTail hν ht
  refine CubicReduction.of_mirror hν ht ?_
  intro n hn Z hd hi u hu hu' b hb
  obtain ⟨φ, hφ, E, hE, hm, T, ⟨tower⟩, test, x, hx, hz, he⟩ := R n hn Z hd hi u hu hu' b hb
  have hzero : x = 0 := by
    by_contra hx'
    exact test.empty tower hν hS h ht (hn.comp hφ.tendsto_atTop) hv h4 ha hp hx
      (hz.aligned (T.heat.positive 1 one_pos) hx T.mirror hx')
  rw [he, hzero, map_zero]

theorem Realizes.closedAt (R : Realizes ν z c Δ β)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : Construction.Displacement.Report.SingleBox ν) (hp : PairTest ν z) :
    ClosedAt ν (magneticTests z) c 3 :=
  closure_of_singleBox hν hS h ht hs
    (R.cubic hν hS h ht (lower_of_singleBox hν hS h ht hs) hp)

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
