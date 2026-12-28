module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Placement

/-! Embed every support in a compact physical set in a single larger
white annulus at each spacing, retaining the two spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical Filter StatisticalMechanics QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed.Construction.Displacement.Report
open PhaseDiagram.Pressure (box_mem_iff)
open White (Index signal)
open White.Predict (Coord)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {K : ℕ} {a : Spacing} {Y : Ramp.Panel}

def width (K : ℕ) (a : Spacing) := K * Recovery.Layer.radius a

def radius (K : ℕ) (a : Spacing) := 4 * width K a

def origin (K : ℕ) (a : Spacing) : Site := Pi.single 0 (10 * (width K a : ℤ))

theorem width_pos (hK : 0 < K) (a : Spacing) : 0 < width K a :=
  Nat.mul_pos hK (Nat.ceil_pos.mpr (inv_pos.mpr a.property))

theorem radius_pos (hK : 0 < K) (a : Spacing) : 0 < radius K a :=
  Nat.mul_pos (by decide) (width_pos hK a)

theorem radius_grows (hK : 0 < K) : Tendsto (radius K) atBot atTop :=
  tendsto_atTop_mono (fun _ => (Nat.le_mul_of_pos_left _ hK).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) Recovery.Layer.grows

/-- A single lattice multiplier works for the compact set at every mesh. -/
theorem cover {U : Set (Point 2)} (hU : IsCompact U) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : Spacing, location a ⁻¹' U ⊆ (box (width K a) : Set Site) := by
  obtain ⟨C,hC⟩ := hU.isBounded.exists_norm_le
  obtain ⟨K,hK⟩ := exists_nat_gt (max C 0)
  refine ⟨K, Nat.cast_pos.mp ((le_max_right _ _).trans_lt hK), ?_⟩
  intro a x hx
  refine (box_mem_iff ..).mpr fun i => ?_
  have h := (norm_le_pi_norm (location a x) i).trans
    ((hC _ hx).trans ((le_max_left _ _).trans hK.le))
  change |a.val * (x i : ℝ)| ≤ K at h
  rw [abs_mul, abs_of_pos a.property, mul_comm, ← le_div_iff₀ a.property, div_eq_mul_inv] at h
  have he : |(x i : ℝ)| ≤ width K a := by
    rw [width, Nat.cast_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
  exact_mod_cast abs_le.mp he

/-- The first coordinate lies between minus eleven and minus nine
widths after translation. The annulus permits eight to twelve. -/
theorem in_band (hK : 0 < K) {x : Site} (hx : x ∈ box (width K a)) :
    x - origin K a ∈ White.band (radius K a) := by
  let n := width K a
  have hn : 0 < n := width_pos hK a
  change x ∈ box n at hx
  change x - Pi.single 0 (10*(n:ℤ)) ∈ box (3*(4*n)) \ box (2*(4*n)-1)
  rw [box_mem_iff] at hx
  rw [Finset.mem_sdiff, box_mem_iff, box_mem_iff]
  constructor
  · intro i
    have hi := hx i
    by_cases h : i = 0
    · subst i
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    simp [h]
    omega
  intro h
  have h₀ := h 0
  have hx₀ := hx 0
  simp only [Pi.sub_apply, Pi.single_eq_same] at h₀
  omega

def embed (hK : 0 < K) (h : Y.support ⊆ box (width K a)) :
    Coord Y ↪ Index (radius K a) where
  toFun i := (⟨i.1.val - origin K a, in_band hK (h i.1.property)⟩, i.2)
  inj' := by
    intro i j he
    have hx : i.1.val - origin K a = j.1.val - origin K a :=
      congrArg Subtype.val (Prod.mk.inj he).1
    exact Prod.ext (Subtype.ext (sub_left_injective hx)) (Prod.mk.inj he).2

theorem read_embed (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ)
    (σ : SpinConfiguration 2) (i : Coord Y) :
    signal ν T (radius K a) (moveSpin (origin K a) σ) (embed hK h i) =
      White.amplitude ν T (radius K a) * (σ i.1.val).val i.2 := by
  change White.amplitude ν T (radius K a) *
    (σ (origin K a + (i.1.val - origin K a))).val i.2 = _
  rw [add_comm, sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
