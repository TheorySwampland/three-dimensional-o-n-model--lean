module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Clear.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Result
import Mathlib.Tactic.FinCases

/-! The cut uses the full first lattice layer and the top square.
The retained angles avoid an open vertical channel of positive
width. Only the weak magnetic projection is required there. -/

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

variable {w s d : ℝ} {x : Site} {n : ℕ}

def boxAt (t : ℝ) (u : ℕ → ℕ) (n : ℕ) := box ⌊t * u n⌋₊

def wall (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) : Set Site :=
  (rim (boxAt t u n) : Set Site) ∪ face h t w s n

def rest (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  wall h t w s n \ hole h t w s n

def openWall (t d : ℝ) : Set (Point 2) :=
  {x | t/2 < ‖x‖ ∧ ‖x‖ < 2*t ∧ (x 2 < t/4 ∨ d/2 < |x 0| ∨ d/2 < |x 1|)}

def closedWall (t d : ℝ) : Set (Point 2) :=
  {x | 3*t/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5*t/4 ∧ (x 2 ≤ 0 ∨ d ≤ |x 0| ∨ d ≤ |x 1|)}

theorem closedWall_compact (t d : ℝ) : IsCompact (closedWall t d) := by
  refine (isCompact_closedBall (0 : Point 2) (5*t/4)).of_isClosed_subset ?_ ?_
  · simp only [closedWall,Set.ofPred_and,Set.ofPred_or]
    apply IsClosed.inter (isClosed_le continuous_const continuous_norm)
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    apply IsClosed.union (isClosed_le (continuous_apply _) continuous_const)
    exact (isClosed_le continuous_const (continuous_apply _).abs).union
      (isClosed_le continuous_const (continuous_apply _).abs)
  exact fun _ hx => Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hx.2.1)

theorem openWall_open (t d : ℝ) : IsOpen (openWall t d) := by
  simp only [openWall,Set.ofPred_and,Set.ofPred_or]
  apply IsOpen.inter (isOpen_lt continuous_const continuous_norm)
  apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
  apply IsOpen.union (isOpen_lt (continuous_apply _) continuous_const)
  exact (isOpen_lt continuous_const (continuous_apply _).abs).union
    (isOpen_lt continuous_const (continuous_apply _).abs)

theorem closedWall_subset (ht : 0 < t) (hd : 0 < d) : closedWall t d ⊆ openWall t d := by
  rintro x ⟨h₁,h₂,h₃⟩
  refine ⟨by linarith,by linarith,?_⟩
  rcases h₃ with hh|hh|hh
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))
  exact .inr (.inr (by linarith))

theorem rim_norm (h : Realizes ν S p u Q) (hx : x ∈ rim (boxAt t u n)) :
    ‖location (Window.mesh h n) x‖ = (Window.mesh h n).val * (level t u n : ℝ) ∧
    ∃ i, |x i| = (level t u n : ℤ) := by
  let b := Window.mesh h n
  have hh := Critical.Activation.neighborhood_box _ (Finset.mem_sdiff.mp hx).1
  have hm : ∀ i, |x i| ≤ (level t u n : ℤ) := fun i =>
    abs_le.mpr ((box_mem_iff _ _).mp hh i)
  have hz := (Finset.mem_sdiff.mp hx).2
  rw [boxAt,box_mem_iff] at hz
  obtain ⟨i,hi⟩ := not_forall.mp hz
  have hi' : |x i| = (level t u n : ℤ) := by
    have hu := hm i
    have hz : ¬ |x i| ≤ (⌊t * u n⌋₊ : ℤ) := fun h => hi (abs_le.mp h)
    unfold level height at hu ⊢
    omega
  have he (i) : ‖location b x i‖ = b.val * (|x i|:ℤ) := by
    change |b.val * x i| = _
    rw [abs_mul,abs_of_pos b.property,Int.cast_abs]
  refine ⟨le_antisymm ?_ ?_,i,hi'⟩
  · have hp := b.property
    change ‖location b x‖ ≤ b.val * (level t u n : ℝ)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg b.property.le (Nat.cast_nonneg _))).mpr fun k => ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm k) hp.le
  have hu := norm_le_pi_norm (location b x) i
  rw [he,hi',Int.cast_natCast] at hu
  exact hu

theorem central (h : Realizes ν S p u Q) (hd : insideRadius w s < outsideRadius w s)
    (hx : x 2 = (level t u n : ℤ))
    (h₁ : |location (Window.mesh h n) x 0| < insideRadius w s)
    (h₂ : |location (Window.mesh h n) x 1| < insideRadius w s) :
    x ∈ hole h t w s n := by
  refine mem_hole.mpr ⟨mem_face.mpr ⟨hx,h₁.trans hd,h₂.trans hd⟩,subset_closure ?_⟩
  simpa [squareUnion,openSquare,point,insideRadius] using And.intro h₂ h₁

theorem rest_side (h : Realizes ν S p u Q) (hd : insideRadius w s < outsideRadius w s)
    (hn : insideRadius w s < (Window.mesh h n).val * (level t u n : ℝ))
    (hx : x ∈ rest h t w s n) :
    let y := location (Window.mesh h n) x
    y 2 ≤ 0 ∨ insideRadius w s ≤ |y 0| ∨ insideRadius w s ≤ |y 1| := by
  dsimp only
  by_contra! hu
  have he : x 2 ≠ (level t u n : ℤ) :=
    fun hz => hx.2 (central h hd hz hu.2.1 hu.2.2)
  rcases hx.1 with hr | hf
  · obtain ⟨_,i,hi⟩ := rim_norm h hr
    have ht : |location (Window.mesh h n) x i| = (Window.mesh h n).val * (level t u n : ℝ) := by
      change |(Window.mesh h n).val * (x i:ℝ)| = _
      rw [abs_mul,abs_of_pos (Window.mesh h n).property,← Int.cast_abs,hi,Int.cast_natCast]
    fin_cases i
    · exact (ht.symm.trans_lt (hu.2.1.trans hn)).false
    · exact (ht.symm.trans_lt (hu.2.2.trans hn)).false
    have hp : 0 < (x 2:ℝ) := pos_of_mul_pos_right hu.1 (Window.mesh h n).property.le
    exact he ((abs_of_pos (Int.cast_pos.mp hp)).symm.trans hi)
  exact he (mem_face.mp hf).1

theorem contained (h : Realizes ν S p u Q)
    (hw : 0 < w) (ht : 16*w < t) (hs : outsideRadius w s < 3*w)
    (hr : insideRadius w s < outsideRadius w s) :
    ∀ᶠ n in atTop, rest h t w s n ⊆ table h (closedWall t (insideRadius w s)) n := by
  have ht' : 0 < t := by linarith
  have hb := level_limit h ht'
  filter_upwards [face_small h ht' hw hs,hb.eventually_const_le (show 3*t/4 < t by linarith),
    hb.eventually_le_const (show t < 5*t/4 by linarith)] with n hf hn hn' x hx
  have ha := rest_side h hr (hn := lt_of_lt_of_le (by linarith only [ht,hs,hr,hw]) hn) hx
  change location (Window.mesh h n) x ∈ closedWall t (insideRadius w s)
  have he : 3*t/4 ≤ ‖location (Window.mesh h n) x‖ ∧
      ‖location (Window.mesh h n) x‖ ≤ 5*t/4 := by
    rcases hx.1 with h₁|h₁
    · rw [(rim_norm h h₁).1]
      exact ⟨hn,hn'⟩
    have hc : ‖center t‖ = t := by rw [center,Pi.norm_single,Real.norm_of_nonneg ht'.le]
    have hd := abs_le.mp ((abs_norm_sub_norm_le (location (Window.mesh h n) x) (center t)).trans
      (show ‖location (Window.mesh h n) x - center t‖ ≤ 3*w by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp (hf h₁)))
    constructor <;> linarith only [hd.1,hd.2,hc,ht,hw]
  exact ⟨he.1,he.2,ha⟩

def retained (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  rest h t w s n ∪ table h (openWall t (insideRadius w s)) n

def localBox (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :=
  face h t w s n ∪ zone h t w n

def cut (h : Realizes ν S p u Q) (U : Ultrafilter ι) (j : ι → ℕ) (t w s : ℝ) :
    Wall.Separation.Patch.Cut (U : Filter ι) (boxAt t u ∘ j) where
  W := wall h t w s ∘ j
  H := rest h t w s ∘ j
  J := ring h t w s ∘ j
  B := face h t w s ∘ j
  D := localBox h t w s ∘ j
  R := retained h t w s ∘ j
  ring := fun _ _ hx => ⟨.inr (ring_subset _ _ _ _ _ hx),fun ha => ha.2 hx⟩
  keep := fun _ _ hx => hx.1
  patch := fun _ => Set.subset_union_right
  left := fun _ => Set.subset_union_left
  right := fun _ => Set.subset_union_left
  overlap := .of_forall fun _ _ hx => Classical.byContradiction fun h' =>
    hx.2.2 ⟨hx.1,h'⟩
  layer := .of_forall fun _ => Set.subset_union_left

theorem weak (h : Realizes ν S p u Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop)
    (hw : 0 < w) (ht : 16*w < t) (hs : outsideRadius w s < 3*w)
    (hd : 0 < insideRadius w s) (hr : insideRadius w s < outsideRadius w s) :
    Weak h U j t (cut h U j t w s).H (cut h U j t w s).R := by
  have hk : Near h U j (closedWall t (insideRadius w s)) (rest h t w s ∘ j) := by
    intro d hd
    filter_upwards [hj.eventually (contained h hw ht hs hr)] with i hi
    exact Set.Subset.trans hi (Set.preimage_mono (Metric.self_subset_thickening hd _))
  exact hk.weak (closedWall_compact ..) hν hS hQ hj (openWall_open ..)
    (closedWall_subset (by linarith) hd) (fun _ hx => ⟨hx.1.le,hx.2.1.le⟩)
    (.of_forall fun _ => Set.subset_union_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
