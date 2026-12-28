module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Extract

/-!
# A countable system closed under all physical translations

Closure is applied to labels before the common extraction. The
operators on the real span are obtained using the differentiated
separated readings. Repeated labels are allowed.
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

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {P : System ν z n E} {x y : E} {v w : Point 2}

open Grading

variable {ι : Type} {Y : ι → PointSource n}

theorem span_range_vector (Y : ι → PointSource n) :
    Submodule.span ℝ (Set.range (vector Y)) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (vector Y))
  have h : span Y ≤ W.map (span Y).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨vector Y i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨y, hy, he⟩ := h x.property
  have hxy : y = x := Subtype.ext he
  exact hxy ▸ hy

theorem Secant.Represents.congr {U V W W' : PointSource n} {i : Fin 3}
    (h : Secant.Represents U V i) (hu : U.X = W.X) (hv : V.X = W'.X) :
    Secant.Represents W W' i := by
  unfold Secant.Represents at *
  rw [← hu, ← hv]
  exact h

structure Seed (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) where
  source : PointSource n
  degree : ∃ p : ℝ, source.Degree p
  singlet : source.Singlet
  invisible : source.Invisible ν (magneticTests z)

namespace Seed

variable {α : Type}

def start (hd : Z.Degree 3) (hi : Z.Invisible ν (magneticTests z)) : Seed ν z n :=
  ⟨Z.source, ⟨3, hd.source⟩, fun j => (Z.admissible j).scalar, hi⟩

def move (hν : IsFreeBoundaryState betaChi ν) (g : Motion) (X : Seed ν z n) :
    Seed ν z n where
  source := g.move X.source
  degree := X.degree.imp fun _ hp => g.degree hp
  singlet := g.singlet X.singlet
  invisible := g.invisible hν X.invisible

theorem successor (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (X : Seed ν z n) (i : Fin 3) :
    ∃ Y : Seed ν z n, Secant.Represents X.source Y.source i := by
  obtain ⟨p, hp⟩ := X.degree
  obtain ⟨U, hu, hd, hi, he⟩ := Secant.exists_secant hν ht hn hp X.singlet X.invisible i
  exact ⟨⟨U, ⟨p+1, hd⟩, hu, hi⟩, he⟩

abbrev Path (α : Type) := List (Motion × (Fin 3 ⊕ α))

variable (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (F : α → Seed ν z n → Seed ν z n)

def descend (X : Seed ν z n) : Path α → Seed ν z n
  | [] => X
  | (g, .inl i) :: l => (successor hν ht hn (move hν g (descend X l)) i).choose
  | (g, .inr a) :: l => F a (move hν g (descend X l))

def sources (Y : ι → Seed ν z n) (w : Path α × ι) : PointSource n :=
  (descend hν ht hn F (Y w.2) w.1).source

theorem family (Y : ι → Seed ν z n) : Family ν z (sources hν ht hn F Y) :=
  ⟨fun w => (descend hν ht hn F (Y w.2) w.1).singlet,
    fun w => (descend hν ht hn F (Y w.2) w.1).invisible,
    fun w => (descend hν ht hn F (Y w.2) w.1).degree⟩

theorem identity (U : PointSource n) : (Motion.identity.move U).X = U.X := by
  funext j σ
  change Motion.identity.act U.X _ _ = _
  rw [Motion.act_apply, Motion.one, Function.comp_id]

theorem represents (Y : ι → Seed ν z n) (i : Fin 3) (w : Motion × Path α × ι) :
    ∃ w', Secant.Represents (orbit (sources hν ht hn F Y) w)
      (orbit (sources hν ht hn F Y) w') i := by
  obtain ⟨g, l, b⟩ := w
  let X := move hν g (descend hν ht hn F (Y b) l)
  let Z := (successor hν ht hn X i).choose
  refine ⟨(Motion.identity, (g, .inl i) :: l, b), ?_⟩
  have hh : Secant.Represents X.source Z.source i := (successor hν ht hn X i).choose_spec
  exact hh.congr rfl (identity Z.source).symm

/-- The image of the original countable family, with its linear
closure under arbitrary finite strings of secants and extra operators. -/
theorem extract [Countable ι] [Countable α] (Y : ι → Seed ν z n) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (E : Type)
      (_ : AddCommGroup E) (_ : Module ℝ E) (P : System ν z (n ∘ φ) E)
      (R : Readings P), Nonempty (Symmetry P) ∧ R.Complete ∧
      (∀ w, ∃ x, (P.source x).X = ((orbit (sources hν ht hn F Y) w).along hφ.tendsto_atTop).X) ∧
      ∀ i, ∃ x, (P.source x).X = ((Y i).source.along hφ.tendsto_atTop).X := by
  let T := sources hν ht hn F Y
  obtain ⟨φ, hφ, P, H, hj, hp⟩ := ((family hν ht hn F Y).orbit_family hν).extract hν ht hn
  let T' := fun i => (T i).along hφ.tendsto_atTop
  let W := orbit T'
  have hV : ∀ x : span W, (P.source x).X = x.val := hp
  have hJ : PointSource.Joint ν W (fun m l => H m (fun i => (false,l i))) :=
    hj.restrict (fun i => (false,i))
  have hg := hn.comp hφ.tendsto_atTop
  obtain ⟨K, hK⟩ := joint_of_span hJ hν ht hg P.degree
    (fun x => (hV x).symm ▸ x.property)
  let R : Readings P := ⟨hg, ht, K, hK⟩
  refine ⟨φ, hφ, span W, inferInstance, inferInstance, P, R,
    ⟨orbit_symmetry (Y := T') hV⟩, R.complete_of_span (vector W) (span_range_vector W) ?_,
    fun w => ⟨vector W w, hV _⟩, ?_⟩
  · intro i w
    obtain ⟨v, hv⟩ := represents hν ht hn F Y i w
    exact ⟨vector W v, (hv.along hφ.tendsto_atTop).congr (hV (vector W w)).symm (hV (vector W v)).symm⟩
  · intro i
    let w : Motion × Path α × ι := (Motion.identity, [], i)
    exact ⟨vector W w, (hV _).trans (identity ((Y i).source.along hφ.tendsto_atTop))⟩

end Seed

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
