module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MoveHole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CompactSlab

/-! Position the two points inside a smaller box and move a finite
sheet past the larger opening. All lengths in the hypotheses are
integer lattice lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

variable {x₀ y₀ : ι → Site} {a₀ a₁ a₂ a₃ : ι → ℤ} {B : ℝ}

/-- The inner box contains both point supports throughout the
permitted range of relative movement. -/
structure Shelter (k : Fin 3) (K : Finset Site) (x y : Site) (r b : ℕ) : Prop where
  low : ∀ u : ℤ, |u| ≤ b → ∀ w ∈ (box r : Set Site), Pi.single k u + x + w ∈ K
  high : ∀ w ∈ (box r : Set Site), y + w ∈ K

/-- The offset of the finite reading is at most one physical unit.
During the terminal interval it misses the entire hole. -/
structure Lane (i k : Fin 3) (L A : Set Site) (v : Site)
    (a₁ a₂ : ℤ) (n q b N : ℕ) : Prop where
  finite : L.Finite
  support : ∀ x ∈ L, v + x ∈ upper i a₁ ∩ lower i a₂
  misses : ∀ u : ℕ, q*n ≤ u → ∀ x ∈ L, off k u v + x ∈ Aᶜ
  width : 4*n ≤ b
  unit : n ≤ N
  offset : v ∈ box N

theorem lane_bound (h : Realizes ν S p u Q) (j : ℕ)
    {s : ℕ} {v : Site} (k : Fin 3) (hv : v ∈ box (u j))
    (hs : s ≤ q * u j + 4 * u j) :
    ‖Stress.position (Window.mesh h j) (off k s v)‖ ≤ (q:ℝ)+5 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ q+5)).mpr
  intro d
  change ‖(u j : ℝ)⁻¹ * ((off k s v d : ℤ) : ℝ)‖ ≤ _
  have hu : 0 < (u j : ℝ) := Nat.cast_pos.mpr (h.pos j)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu]
  have hbound : |off k s v d| ≤ (u j : ℤ) + s := by
    have := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hv d
    by_cases he : d = k
    · rw [off,Pi.sub_apply,← he,Pi.single_eq_same,abs_le]
      omega
    rw [off,Pi.sub_apply,Pi.single_eq_of_ne he,abs_le]
    omega
  have hb : |((off k s v d : ℤ) : ℝ)| ≤ (u j : ℝ) + s := by exact_mod_cast hbound
  have hs' : (s:ℝ) ≤ q * (u j : ℝ) + 4 * u j := by exact_mod_cast hs
  exact hb.trans (by linarith only [hs'])

theorem shelter_on (hl : ∀ᶠ w in l, Loaded i (a₀ w) (a₃ w) (x₀ w) (y₀ w) (r w) B (P w))
    (hs : ∀ᶠ w in l, Shelter k (K (j w)) (x₀ w) (y₀ w) (r w) (b w))
    (hz : ∀ᶠ w in l, |(s w:ℤ)-z w| ≤ b w) :
    ∀ᶠ w in l, DependsOn (cluster k (P w) (s w) (z w)) (K (j w) : Set Site) := by
  filter_upwards [hl,hs,hz] with w hw hu hv
  refine cluster_on hw.low hw.high ?_ hu.high
  intro p hp
  rw [← Pi.single_sub]
  exact hu.low _ hv p hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
