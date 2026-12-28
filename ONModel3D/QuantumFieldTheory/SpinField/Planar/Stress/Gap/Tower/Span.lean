module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.System

/-!
# Taking the linear span of source sequences

A countable family suffices before passing to a subsequence. After
restricting to that subsequence we allow all real linear combinations,
including those decided using the limiting readings.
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

variable {ι : Type} {Y : ι → PointSource n} {f g : ℕ → Observable}

def span (Y : ι → PointSource n) : Submodule ℝ (ℕ → Observable) :=
  Submodule.span ℝ (Set.range fun i => (Y i).X)

def vector (Y : ι → PointSource n) (i : ι) : span Y :=
  ⟨(Y i).X, Submodule.subset_span ⟨i, rfl⟩⟩

structure Family (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {n : ℕ → ℕ} (Y : ι → PointSource n) : Prop where
  singlet : ∀ i, (Y i).Singlet
  invisible : ∀ i, (Y i).Invisible ν (magneticTests z)
  degree : ∀ i, ∃ p : ℝ, (Y i).Degree p

namespace Family

theorem along (h : Family ν z Y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Family ν z fun i => (Y i).along hφ := by
  refine ⟨fun i j => h.singlet i (φ j), fun i => (h.invisible i).along hφ, fun i => ?_⟩
  obtain ⟨p, hp⟩ := h.degree i
  exact ⟨p, hp.along hφ⟩

theorem represent (h : Family ν z Y) (hf : f ∈ span Y) :
    ∃ V : PointSource n, V.X = f ∧ V.Singlet ∧ V.Invisible ν (magneticTests z) ∧
      ∃ p : ℝ, V.Degree p := by
  unfold span at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact ⟨Y i, rfl, h.singlet i, h.invisible i, h.degree i⟩
  | zero =>
    refine ⟨PointSource.zero n, rfl, ?_, PointSource.zero_invisible n ν _,
      0, (PointSource.zero_null n).degree 0⟩
    intro j
    exact ⟨(PointSource.zero n).bounded j, ⟨_, (PointSource.zero n).support j⟩,
      fun _ _ _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨U, rfl, hu, hi, p, hp⟩ := hf
    obtain ⟨V, rfl, hv, hj, q, hq⟩ := hg
    exact ⟨U.add V, rfl, hu.add hv, hi.add hj, max p q,
      (hp.mono (le_max_left _ _)).add (hq.mono (le_max_right _ _))⟩
  | smul b f _ hf =>
    obtain ⟨U, rfl, hu, hi, p, hp⟩ := hf
    exact ⟨U.smul b, rfl, hu.smul b, hi.smul b, p, hp.smul b⟩

theorem bounded (h : Family ν z Y) (hf : f ∈ span Y) : ∀ j, IsBoundedObservable (f j) := by
  obtain ⟨U, rfl, _⟩ := h.represent hf
  exact U.bounded

theorem regular_left (h : Family ν z Y) (hf : f ∈ span Y)
    (hg : ∀ j, IsBoundedObservable (g j)) (hr : ∀ i, Regular ν n (Y i).X g) :
    Regular ν n f g := by
  unfold span at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact hr i
  | zero => exact regular_zero ν _ _
  | add f l hf hl hf' hl' => exact hf'.add hl' (h.bounded hf) (h.bounded hl) hg
  | smul b f _ hf => exact hf.smul b

theorem regular_span (h : Family ν z Y) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ∈ span Y) (hg : g ∈ span Y)
    (hr : ∀ i j, Regular ν n (Y i).X (Y j).X) : Regular ν n f g := by
  refine h.regular_left hf (h.bounded hg) fun i => ?_
  have hi := h.regular_left hg (Y i).bounded fun j => hr j i
  exact hi.comm hν (h.bounded hg) (Y i).bounded

theorem exists_system (h : Family ν z Y) (hν : IsFreeBoundaryState betaChi ν)
    (hr : ∀ i j, Regular ν n (Y i).X (Y j).X) :
    ∃ P : System ν z n (span Y), ∀ x, (P.source x).X = x.val := by
  choose F hF hs hi hd using fun x : span Y => h.represent x.property
  refine ⟨⟨hν, F, ?_, ?_, hd, hs, hi, ?_⟩, hF⟩
  · intro x y
    rw [hF, hF, hF]
    rfl
  · intro b x
    rw [hF, hF]
    rfl
  · intro x y
    rw [hF, hF]
    exact h.regular_span hν x.property y.property hr

end Family

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
