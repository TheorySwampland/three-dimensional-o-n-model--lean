module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeMirror
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedMoment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! The sites read by a joint field at one scale. A test which
vanishes on the closed negative side reads only sites of the closed positive
half-space, because the ends of a bond lie on the same side as its midpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The sites read by the joint field of a test. -/
def siteSupport (r : Scale) (w : Test) : Set Site :=
  {x | w none (samplePoint r x) ≠ 0} ∪ ⋃ i : Fin 3, ({x | w (some i) (bondPoint r i x) ≠ 0} ∪
    (· + Pi.single i 1) '' {x | w (some i) (bondPoint r i x) ≠ 0})

theorem finite_siteSupport {w : Test} (hw : Compact w) (r : Scale) : (siteSupport r w).Finite := by
  refine Set.Finite.union ?_ (Set.finite_iUnion fun i =>
    (finite_bond (hw (some i)) r i).union ((finite_bond (hw (some i)) r i).image _))
  obtain ⟨n,hn⟩ := exists_sample_box r _ (hw none)
  refine (box n).finite_toSet.subset fun x hx => ?_
  by_contra h
  exact hx (hn x h)

theorem dependsOn_joint (v y : SpinSpace N) (r : Scale) (w : Test) :
    DependsOn (jointField β T v y r w) (siteSupport r w) := by
  intro σ τ h
  refine congrArg₂ (· + ·) (congrArg (r.val ^ (-(3:ℝ)/2) * ·)
    (Finset.sum_congr rfl fun i _ => tsum_congr fun x => ?_)) ?_
  · by_cases hx : w (some i) (bondPoint r i x) = 0
    · simp only [hx, zero_mul]
    · have h1 : x ∈ siteSupport r w := .inr (Set.mem_iUnion.mpr ⟨i, .inl hx⟩)
      have h2 : x + Pi.single i 1 ∈ siteSupport r w :=
        .inr (Set.mem_iUnion.mpr ⟨i, .inr ⟨x, hx, rfl⟩⟩)
      rw [current, current, h x h1, h _ h2]
  · refine dependsOn_fluctuation v r (directionTest y (w none)) fun x hx => h x (.inl fun h0 => hx ?_)
    rw [directionTest_apply, h0, zero_smul]

theorem height_add (w : Normal) (x z : Site) :
    w.mirror.height (x + z) = w.mirror.height x + w.mirror.height z := by
  have h (x : Site) : w.level (latticePoint 1 x) = (w.mirror.height x : ℝ) := by
    rw [← w.mirror_level, w.mirror.level_grid, one_mul]
  have h1 : latticePoint 1 (x + z) = latticePoint 1 x + latticePoint 1 z := by
    funext i
    simp [latticePoint]
  have h2 := h (x + z)
  rw [h1, w.level_add, h, h] at h2
  exact_mod_cast h2.symm

theorem height_single (w : Normal) (i : Fin 3) :
    w.mirror.height (Pi.single i 1) = 0 ∨ w.mirror.height (Pi.single i 1) = 1 := by
  cases w with
  | axis a =>
    change (Pi.single i 1 : Site) a = 0 ∨ (Pi.single i 1 : Site) a = 1
    by_cases h : a = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  | diagonal a b hab =>
    change (Pi.single i 1 : Site) a + (Pi.single i 1 : Site) b = 0 ∨
      (Pi.single i 1 : Site) a + (Pi.single i 1 : Site) b = 1
    by_cases h : a = i
    · subst h
      simp [Pi.single_eq_of_ne hab.symm]
    · by_cases h' : b = i
      · subst h'
        simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem level_sample (w : Normal) (r : Scale) (x : Site) :
    w.level (samplePoint r x) = r.val⁻¹ * (w.mirror.height x : ℝ) := by
  rw [samplePoint_eq_latticePoint, ← w.mirror_level, w.mirror.level_grid]

/-- A test on the open positive side reads only sites of nonnegative height. -/
theorem siteSupport_subset (w : Normal) (r : Scale) {v : Test}
    (hv : ∀ b y, w.level y ≤ 0 → v b y = 0) :
    siteSupport r v ⊆ {x | 0 ≤ w.mirror.height x} := by
  have hr : (0:ℝ) < r.val := r.property
  have hl (x : Site) : samplePoint ⟨1, zero_lt_one⟩ x = latticePoint 1 x := by
    rw [samplePoint_eq_latticePoint, inv_one]
  have he (i : Fin 3) : w.level (Pi.single i 1 : Point 2) =
      (w.mirror.height (Pi.single i 1) : ℝ) := by
    have h1 : latticePoint 1 (Pi.single i 1) = (Pi.single i 1 : Point 2) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [latticePoint]
      · simp [latticePoint, Pi.single_eq_of_ne hj]
    rw [← h1, ← w.mirror_level, w.mirror.level_grid, one_mul]
  have hb (i : Fin 3) (x : Site) (h : v (some i) (bondPoint r i x) ≠ 0) :
      0 ≤ w.mirror.height x ∧ 0 ≤ w.mirror.height (x + Pi.single i 1) := by
    have h1 : 0 < w.level (bondPoint r i x) := by
      by_contra hn
      exact h (hv _ _ (not_lt.mp hn))
    rw [bondPoint, w.level_add, w.level_smul, level_sample, he] at h1
    have h2 : 0 < 2 * (w.mirror.height x : ℝ) + (w.mirror.height (Pi.single i 1) : ℝ) := by
      have h3 := mul_pos (mul_pos two_pos hr) h1
      field_simp at h3
      linarith only [h3]
    have h3 : 0 < 2 * w.mirror.height x + w.mirror.height (Pi.single i 1) := by exact_mod_cast h2
    rw [height_add]
    rcases height_single w i with h4 | h4 <;> rw [h4] at h3 ⊢ <;> constructor <;> omega
  rintro x (hx | hx)
  · have h1 : 0 < w.level (samplePoint r x) := by
      by_contra hn
      exact hx (hv _ _ (not_lt.mp hn))
    rw [level_sample] at h1
    have h2 := (mul_pos_iff_of_pos_left (inv_pos.mpr hr)).mp h1
    exact (by exact_mod_cast h2 : 0 < w.mirror.height x).le
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rcases hi with hi | ⟨z,hz,rfl⟩
    · exact (hb i x hi).1
    · exact (hb i z hz).2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
