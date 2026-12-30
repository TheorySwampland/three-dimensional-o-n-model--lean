module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Clear.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Extension

/-! Enlarge the observed wall by the entire top plane. Everything
in the enlarged table lies on the same side of this plane. This
reduces angular comparison to one side only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm)
open NonGaussian (betaChi)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Plane (Realization Transports)
open Recovery.Strong.Mesh (field)
open Collar (Sample Reads Near Forecast score table)
open scoped Topology BoundedContinuousFunction

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t c : ℝ} {b : ℕ → ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ι} {j : ι → ℕ}
    {D : ℕ → Set Site} {R : ι → Set Site} {τ : Field 2 ≃ᵐ Field 2}
    {F : Field 2 →ᵇ ℝ}
open PhaseDiagram.Pressure (box_mem_iff)
open Equator.Loop.Time.Lower.Contact (squareUnion openSquare)
open Recovery.Plane.Contact (collarInner)
open Wall (rim)

variable {w s : ℝ} {x : Site} {n : ℕ}

def plane (t : ℝ) (u : ℕ → ℕ) (n : ℕ) : Set Site :=
  Stiffness.Markov.level 2 (level t u n)

def extended (t : ℝ) (u : ℕ → ℕ) (n : ℕ) : Set Site :=
  (rim (boxAt t u n) : Set Site) ∪ plane t u n

def kept (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  extended t u n \ hole h t w s n

def core (h : Realizes ν S p u Q) (t w : ℝ) (n : ℕ) : Set Site :=
  {x | x 2 = (level t u n : ℤ) ∧ |location (Window.mesh h n) x 0| < w ∧
    |location (Window.mesh h n) x 1| < w}

def remote (h : Realizes ν S p u Q) (t w : ℝ) (n : ℕ) :=
  extended t u n \ core h t w n

def bandAt (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  face h t w s n \ core h t w n

theorem face_plane (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :
    face h t w s n ⊆ plane t u n := fun _ hx => (mem_face.mp hx).1

theorem wall_subset (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :
    wall h t w s n ⊆ extended t u n :=
  Set.union_subset_union Set.Subset.rfl (face_plane ..)

theorem meet (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :
    kept h t w s n ∩ wall h t w s n = rest h t w s n := by
  ext x
  exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,fun hx => ⟨⟨wall_subset _ _ _ _ _ hx.1,hx.2⟩,hx.1⟩⟩

theorem extended_below (t : ℝ) (u : ℕ → ℕ) (n : ℕ) :
    extended t u n ⊆ Stiffness.Markov.lower 2 (level t u n) := by
  rintro x (hx | hx)
  · have hh := Critical.Activation.neighborhood_box _ (Finset.mem_sdiff.mp hx).1
    exact ((box_mem_iff _ _).mp hh 2).2
  exact le_of_eq hx

theorem hole_small (hx : x ∈ hole h t w s n) :
    |location (Window.mesh h n) x 0| ≤ insideRadius w s ∧
    |location (Window.mesh h n) x 1| ≤ insideRadius w s := by
  let d := insideRadius w s
  have hu : IsClosed {z : ℂ | |z.im| ≤ d ∧ |z.re| ≤ d} := by
    simp only [Set.ofPred_and]
    exact (isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le Complex.continuous_re.abs continuous_const)
  have hv : squareUnion {0} d ⊆ {z : ℂ | |z.im| ≤ d ∧ |z.re| ≤ d} := by
    intro z hz
    simp [squareUnion,openSquare] at hz
    exact ⟨hz.2.le,hz.1.le⟩
  exact closure_minimal hv hu (mem_hole.mp hx).2

theorem hole_subset (t : ℝ) (h : Realizes ν S p u Q)
    (hi : insideRadius w s < w) (n : ℕ) : hole h t w s n ⊆ core h t w n := by
  intro x hx
  have hb := hole_small hx
  exact ⟨(mem_face.mp hx.1).1,hb.1.trans_lt hi,hb.2.trans_lt hi⟩

theorem layers (h : Realizes ν S p u Q) (t : ℝ)
    (hi : insideRadius w s < w) (ho : w < outsideRadius w s) (n : ℕ) :
    Layer (extended t u n) (face h t w s n) (remote h t w n) (kept h t w s n)
      (ring h t w s n) (bandAt h t w s n) := by
  have he : face h t w s n ⊆ extended t u n := (face_plane ..).trans Set.subset_union_right
  have hc : core h t w n ⊆ face h t w s n := fun _ hx =>
    mem_face.mpr ⟨hx.1,hx.2.1.trans ho,hx.2.2.trans ho⟩
  refine ⟨?_,Set.sdiff_subset_sdiff Set.Subset.rfl (hole_subset t h hi n),?_,?_⟩
  · unfold remote
    exact Set.Subset.antisymm (fun x hx => (Classical.em (x ∈ core h t w n)).elim
      (fun hz => .inl (hc hz)) (fun hz => .inr ⟨hx,hz⟩))
      (Set.union_subset he Set.sdiff_subset)
  · ext x
    exact ⟨fun hx => Classical.byContradiction fun h' => hx.2.2 ⟨hx.1,h'⟩,
      fun hx => ⟨ring_subset _ _ _ _ _ hx,he (ring_subset _ _ _ _ _ hx),fun h' => h'.2 hx⟩⟩
  ext x
  exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,he hx.1,hx.2⟩⟩

theorem separated (h : Realizes ν S p u Q) (hw : 0 < w)
    (ht : 16*w < t) (ho : 2*w < outsideRadius w s) :
    ∀ᶠ n in atTop, ∀ x ∈ remote h t w n \ bandAt h t w s n,
      7*w/4 ≤ dist (location (Window.mesh h n) x) (center t) := by
  have ht' : 0 < t := by linarith
  filter_upwards [(level_limit h ht').eventually_const_lt (show 7*w/4 < t by linarith)]
    with n hn x hx
  have hnf : x ∉ face h t w s n := fun ha => hx.2 ⟨ha,hx.1.2⟩
  by_contra! hh
  have hz (i) := (dist_le_pi_dist (location (Window.mesh h n) x) (center t) i).trans_lt hh
  have h₀ : |location (Window.mesh h n) x 0| < 7*w/4 := by
    simpa [center,Real.dist_eq] using hz 0
  have h₁ : |location (Window.mesh h n) x 1| < 7*w/4 := by
    simpa [center,Real.dist_eq] using hz 1
  have hl : 7*w/4 < outsideRadius w s := by linarith
  have hs : x 2 ≠ level t u n := fun he =>
    hnf (mem_face.mpr ⟨he,h₀.trans hl,h₁.trans hl⟩)
  rcases hx.1.1 with hr|hi
  · obtain ⟨_,i,hi⟩ := rim_norm h hr
    have he : |location (Window.mesh h n) x i| = (Window.mesh h n).val * (level t u n : ℝ) := by
      change |(Window.mesh h n).val * (x i:ℝ)| = _
      rw [abs_mul,abs_of_pos (Window.mesh h n).property,← Int.cast_abs,hi,Int.cast_natCast]
    fin_cases i
    · exact (he.symm.trans_lt (h₀.trans hn)).false
    · exact (he.symm.trans_lt (h₁.trans hn)).false
    have h₂ : |location (Window.mesh h n) x 2 - t| < 7*w/4 := by
      simpa [center,Real.dist_eq] using hz 2
    have hp : 0 < location (Window.mesh h n) x 2 := by
      linarith only [(abs_lt.mp h₂).1,hw,ht]
    have hx' : 0 < (x 2:ℝ) := pos_of_mul_pos_right hp (Window.mesh h n).property.le
    exact hs ((abs_of_pos (Int.cast_pos.mp hx')).symm.trans hi)
  exact hs hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
