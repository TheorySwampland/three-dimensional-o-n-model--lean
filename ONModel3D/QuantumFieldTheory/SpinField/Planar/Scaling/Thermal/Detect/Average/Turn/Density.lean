module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Next

/-! The local occupancy and pair-count tests used before processing a
level, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {U : Finset Site}

def crowd (u : ℕ) (x : ℝ) := N^(t.δ - 3 + 3*x) * t.survival u

def nearby (ω : t.Ω U) (z : t.Stops U) (u : ℕ) (b : ↥(t.B U)) (x : ℝ) :=
  (t.selected ω ∩ t.alive u z).filter fun a =>
    dist (Geometry.location t.r ω a) (Geometry.location t.r ω b) ≤ t.r * N^x

def pairs (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) (b : ↥(t.B U)) (y x : ℝ) :=
  (t.nearby ω z u b y ×ˢ t.nearby ω z v b y).filter fun p =>
    p.1 ≠ p.2 ∧ dist (Geometry.location t.r ω p.1) (Geometry.location t.r ω p.2) ≤ t.r * N^x

structure Sparse (ω : t.Ω U) (i : ℕ) (z : t.Stops U) : Prop where
  single : ∀ u ≤ i, ∀ b : ↥(t.B U), ∀ x ∈ Set.Icc 0 (t.height (i+1)),
    ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α) * (1 + t.crowd u x)
  apart : ∀ u ≤ i, ∀ v ≤ i, |t.height u - t.height v| ≤ separation t.α →
    ∀ b ∈ t.selected ω ∩ t.alive u z, ∀ c ∈ t.selected ω ∩ t.alive v z, b ≠ c →
      t.r * N^(max (t.height u) (t.height v) + separation t.α) ≤
        dist (Geometry.location t.r ω b) (Geometry.location t.r ω c)
  pair : ∀ u ≤ i, ∀ v ≤ i, ∀ b : ↥(t.B U), ∀ x ∈ Set.Icc 0 (t.height (i+1)),
    ((t.pairs ω z u v b (t.height (i+1)) x).card : ℝ) ≤ N^(tolerance t.α) *
      (1 + t.crowd u x + t.crowd v x + t.crowd u (t.height (i+1)) * t.crowd v x)

def good (ω : t.Ω U) (i : ℕ) := {z | t.Sparse ω i z}

private theorem sparse_transfer (ω : t.Ω U) (i : ℕ) (z z' : t.Stops U)
    (hz : ∀ u ≤ i, t.alive u z = t.alive u z') (h : t.Sparse ω i z) :
    t.Sparse ω i z' := by
  constructor
  · intro u hu b x hx
    simpa only [nearby,hz u hu] using h.single u hu b x hx
  · intro u hu v hv
    rw [← hz u hu,← hz v hv]
    exact h.apart u hu v hv
  · intro u hu v hv b x hx
    simpa only [pairs,nearby,hz u hu,hz v hv] using h.pair u hu v hv b x hx

theorem good_adapted (ω : t.Ω U) (i : ℕ) : t.Adapted i (t.good ω i) :=
  fun z z' h => ⟨t.sparse_transfer ω i z z' h,t.sparse_transfer ω i z' z
    (fun u hu => (h u hu).symm)⟩

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open NonGaussian.Threshold (axial)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {U : Finset Site}

def past (ω : t.Ω U) (z : t.Stops U) (i : ℕ) (b : ↥(t.B U)) :=
  (t.nearby ω z 0 b (t.height (i+1))).filter fun a => a ≠ b ∧ (z a).val < i

def strength (u : ℕ) := trialWeight ν t.r N t.α (step t.J) (t.height u)

def reach (ω : t.Ω U) (z : t.Stops U) (a b : ↥(t.B U)) :=
  max (max (t.length (z a).val) (t.length (z b).val))
    ⌊dist (Geometry.location t.r ω a) (Geometry.location t.r ω b)⌋₊

def boundaryFee (ω : t.Ω U) (z : t.Stops U) (i : ℕ) (b : ↥(t.B U)) :=
  ∑ a ∈ t.past ω z i b,
    (t.strength (z a).val)^2 * NonGaussian.Threshold.axial ν (max 1 (Scale.radius t.r N (t.height i - t.σ)))

def pairFee (ω : t.Ω U) (z : t.Stops U) (i : ℕ) (b : ↥(t.B U)) :=
  ∑ a ∈ t.past ω z i b, ∑ c ∈ (t.past ω z i b).erase a,
    (t.strength (z a).val * t.strength (z c).val * NonGaussian.Threshold.axial ν (t.reach ω z a c))^2

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open Trial.Magnetic (Entry old fresh old_fresh)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {H : Finset Trial.Magnetic.Entry → ℝ} {P : Finset Label} {D : Finset Trial.Magnetic.Entry} {J : ℝ}
    {c : Site} (ω : t.Ω U)

theorem terminal_subset {z : t.Stops U} (hz : ¬(t.alive t.f z).Nonempty) :
    t.stage ω t.f ∅ z ⊆ Trial.Magnetic.fresh (t.complete U ω z) := by
  intro a ha
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
  have he : (z b).val < t.f :=
    lt_of_not_ge fun h => hz ⟨b,(t.mem_alive ..).mpr h⟩
  simp only [notMem_empty,ite_false,response,ite_eq_left he,trialAt] at hb
  exact image_mono _ (singleton_subset_iff.mpr (t.mem_complete.mpr ⟨b,he,rfl⟩)) hb

theorem terminal (hs : Submodular H) (hu : U ⊆ move c (box (2*R))) (hj : 0 ≤ J)
    (h : ∀ z, t.value ω H (Trial.Magnetic.old P) D t.f z ≤ J) :
    (∫ z, t.value ω H (Trial.Magnetic.old P) D t.f z ∂t.exits U) ≤
      (∫ z, cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.fresh (t.complete U ω z)) ∂t.exits U) +
        343 * N^(-epsilon t.α) * J := by
  let S : Set (t.Stops U) := {z | (t.alive t.f z).Nonempty}
  have hp (z : t.Stops U) : t.value ω H (Trial.Magnetic.old P) D t.f z ≤
      cmi H (Trial.Magnetic.old P) D (Trial.Magnetic.fresh (t.complete U ω z)) + S.indicator (fun _ => J) z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact le_add_of_nonneg_of_le (hs.cmi_nonneg_of_disjoint (Trial.Magnetic.old_fresh ..)) (h z)
    rw [Set.indicator_of_notMem hz,add_zero]
    exact hs.cmi_mono (Subset.refl _) (t.terminal_subset ω hz) (Trial.Magnetic.old_fresh ..)
  have he := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite hp
  rw [integral_add .of_finite .of_finite,integral_indicator (Set.to_countable S).measurableSet,
    setIntegral_const,smul_eq_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (t.terminal_probability hu) hj))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
