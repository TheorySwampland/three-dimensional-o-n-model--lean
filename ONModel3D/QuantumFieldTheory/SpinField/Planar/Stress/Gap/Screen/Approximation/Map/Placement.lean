module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! # Compact placements of the annulus and their rounded images -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Transport

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a L δ ε : ℝ}
    {n : ℕ → ℕ} {A r m : ℕ} {F : Point 2 → Point 2} {φ : Point 2 → ℝ}

def region : Set (Point 2) := {x | 12 ≤ ‖x‖ ∧ ‖x‖ ≤ 18}

structure Placement (K : Kernel 2) (F : Point 2 → Point 2) (φ : Point 2 → ℝ) : Prop where
  continuous : ContinuousOn F region
  weight : ContinuousOn φ region
  bounds : ∃ L : ℝ, 0 < L ∧ ∀ x ∈ region, ∀ y ∈ region,
    dist x y ≤ L * dist (F x) (F y) ∧ dist (F x) (F y) ≤ L * dist x y
  covariant : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
    (∀ i, x i ∈ region) → K m l x = (∏ i, φ (x i)) * K m l (F ∘ x)

/-- Round after applying the continuum map and the common magnification. -/
def placed (F : Point 2 → Point 2) (a : ℝ) (r : ℕ) (x : Site) : Site :=
  Collision.cell (mesh r) (a • F (position (mesh r) x))

def multiplier (φ : Point 2 → ℝ) (Δ a : ℝ) (r : ℕ) (x : Site) : ℝ :=
  a^Δ * φ (position (mesh r) x)

theorem placed_dist (F : Point 2 → Point 2) (a : ℝ) (r : ℕ) (x : Site) :
    dist (position (mesh r) (placed F a r x)) (a • F (position (mesh r) x)) ≤ (mesh r).val :=
  Collision.rounded_dist _ _

theorem region_compact : IsCompact region := by
  have h : region = {x : Point 2 | 12 ≤ ‖x‖} ∩ Metric.closedBall 0 18 := by
    ext x
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem site_distance (b : Spacing) (x y : Site) :
    dist (position b x) (position b y) = b.val * dist x y :=
  dist_sample_site b x y

theorem site_apart {x y : Site} (h : x ≠ y) : 1 ≤ dist x y := by
  by_contra! hd
  rw [dist_eq_norm] at hd
  apply h
  funext i
  have ht := (norm_le_pi_norm (x-y) i).trans_lt hd
  rw [Int.norm_eq_abs] at ht
  have hi : |(x-y) i| < (1 : ℤ) := by exact_mod_cast ht
  rw [Pi.sub_apply, abs_lt] at hi
  omega

theorem shell_region (hr : 0 < r) {x : Site} (hx : x ∈ shell r) :
    position (mesh r) x ∈ region := by
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  have hlo : ((12*r:ℕ):ℝ) ≤ ‖x‖ := by
    by_contra! h
    apply hx'
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
    intro i
    have ht := (norm_le_pi_norm x i).trans_lt h
    rw [Int.norm_eq_abs] at ht
    have hi : |x i| < ((12*r:ℕ):ℤ) := by exact_mod_cast ht
    rw [abs_lt] at hi
    omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  change 12 ≤ ‖position (mesh r) x‖ ∧ ‖position (mesh r) x‖ ≤ 18
  rw [show ‖position (mesh r) x‖ = (mesh r).val * ‖x‖ from norm_sample_site _ _,
    mesh_val hr, ← div_eq_inv_mul, le_div_iff₀ hr', div_le_iff₀ hr']
  exact_mod_cast And.intro hlo (mem_box_norm.mp hx)

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
