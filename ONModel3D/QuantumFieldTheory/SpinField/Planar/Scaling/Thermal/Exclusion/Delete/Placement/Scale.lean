module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement.Pair

/-! A near source can be predicted at one sixteenth of its wall
radius. For the translated far source the unit physical radius suffices.
Only these two radii are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement

open Filter MeasureTheory StatisticalMechanics
open Thermal.Ring (inner)
open Single (depth)
open Stress.Fixed (prediction)
open Wall (Geometry nearScale farScale vacuum)
open scoped Topology

variable {B K n t r : ℕ} {d M : ℝ}

def scale (B K : ℕ) := inner B K / (64 * B : ℝ)

theorem scale_pos (hB : 8 < B) (hK : 256 ≤ K) : 0 < scale B K := by
  have hi := Ring.inner_pos hB hK
  unfold scale
  positivity

theorem fits (hB : 8 < B) (hK : 256 ≤ K) (n : ℕ) :
    4 * ⌊scale B K * n⌋₊ ≤ depth B K n true := by
  have hi := Ring.inner_pos hB hK
  have hp := scale_pos hB hK
  change _ ≤ ⌊inner B K / (8 * B : ℝ) * n⌋₊
  refine (Nat.le_floor_iff (by positivity)).mpr ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have he : inner B K / (8 * B : ℝ) * n = 8 * (scale B K * n) := by
    unfold scale
    ring
  linarith only [he,Nat.floor_le (by positivity : 0 ≤ scale B K * n),
    mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)]

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

/-- A nonnegative local array and a bound on its free prediction at
a single fixed physical radius. -/
def Local (l : Filter ι) (N : ι → ℕ) (a : ℝ) (X : ι → Wall.Observable) : Prop :=
  ∃ M : ℝ, ∀ᶠ i in l, (∀ σ, 0 ≤ X i σ) ∧
    DependsOn (X i) (box ⌊a * N i⌋₊ : Set Site) ∧ prediction (X i) ⌊a * N i⌋₊ ≤ M

theorem at_unit {Z : ι → Wall.Observable} (h : Local l N 1 Z) :
    ∃ M : ℝ, ∀ᶠ i in l, (∀ σ, 0 ≤ Z i σ) ∧
      DependsOn (Z i) (box (N i) : Set Site) ∧ prediction (Z i) (N i) ≤ M := by
  simpa only [Local,one_mul,Nat.floor_natCast] using h

theorem at_pair (hB : 8 < B) (hK : 256 ≤ K) (hu : Tendsto N l atTop)
    {X Z : ι → Wall.Observable} {x : ι → Site} (hX : Local l N (scale B K) X)
    (hZ : Local l N 1 Z) (hx : ∀ᶠ i in l, 40 * (↑(4 * B * N i : ℕ) : ℝ) ≤ ‖x i‖)
    (d : ℝ) : ∃ M : ℝ, ∀ᶠ i in l, ∃ p : Wall.Pair, Geometry p B K (N i) ∧ p.X = X i ∧
      (∀ σ, p.Y σ = Z i (shift (x i) σ)) ∧ Source.Prepared p B K (N i) d M := by
  obtain ⟨I,hi⟩ := hX
  obtain ⟨O,ho⟩ := at_unit hZ
  have hm := (tendsto_nat_floor_mul_atTop _ (scale_pos hB hK)).comp hu
  refine ⟨max (nearScale B K d * I) (farScale B d * O),?_⟩
  filter_upwards [hi,ho,hx,hu.eventually (Ring.eventually_fits hB hK),
    hu.eventually (Wall.eventually_steps hB hK),hm.eventually (eventually_ge_atTop 2)]
    with i h₁ h₂ h₃ hf hs ht
  have hh : (N i : ℝ) ≤ (↑(4 * B * N i : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (N i) (show 0 < 4 * B by positivity)
  exact exists_pair hB hK hf hs ht (fits hB hK _) ((by decide : 1 ≤ 2).trans hf.outer_steps)
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 40)).trans h₃) h₃
    h₁.1 h₂.1 h₁.2.1 h₂.2.1
    ((mul_le_mul_of_nonneg_left h₁.2.2 (by unfold nearScale Ring.inner; positivity)).trans
      (le_max_left _ _))
    ((mul_le_mul_of_nonneg_left h₂.2.2 (by unfold farScale; positivity)).trans
      (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement
end
