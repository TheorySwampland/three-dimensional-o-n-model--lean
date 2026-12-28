module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated

/-!
# Bounded densities between a cube and its outside

The ratio of the two radii can be any number larger than one. The first
bound compares a cube with the outside of the double cube inside a free
box. The second compares a double cube with the far outside in the full
state. Both use a gate between the two regions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r a b c m : ℕ} {A C : ℝ}

theorem box_mono {a b : ℕ} (h : a ≤ b) : box a ⊆ box b := Cut.box_subset h

theorem not_box {x : Site} {n : ℕ} (h : x ∉ box n) : (n : ℝ) + 1 ≤ ‖x‖ := by
  by_contra! hn
  refine h (mem_box_norm.mpr ?_)
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun i => ?_
  have hi := (norm_le_pi_norm x i).trans_lt hn
  rw [Int.norm_eq_abs] at hi ⊢
  have : |x i| < (n : ℤ) + 1 := by exact_mod_cast hi
  exact_mod_cast Int.lt_add_one_iff.mp this

/-- The gate from a cube to a wall outside. -/
theorem inner_gate (ht : Current.BoundedTwist) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (D : Finset Site), 5 + a < b → (a : ℝ) ≤ q * ((b : ℝ) - a) →
      Cost betaChi D (box a) (cubeWall b) C := by
  obtain ⟨C, hC, h⟩ := Angle.uniformCross_ratio ht hq
  refine ⟨Real.exp (2 * C), Real.exp_pos _, fun a b D hab hr => ?_⟩
  have hab' : (5 : ℝ) + a < b := by exact_mod_cast hab
  refine Angle.UniformCross.cost (h ((b : ℝ) - a) (by linarith) 0 D _ _ (fun x hx => ?_)
    fun x hx y hy => ?_) ?_
  · rw [sub_zero]
    exact (mem_box_norm.mp hx).trans hr
  · have h₁ := mem_box_norm.mp hx
    have h₂ := not_box (Finset.mem_sdiff.mp hy).2
    have h₃ : (((b - 1 : ℕ) : ℝ)) + 1 = b := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have h₄ := norm_sub_norm_le y x
    linarith
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hy).2 (box_mono (by omega) hx)

/-- The gate from the outside of a cube to a wall inside. -/
theorem outer_gate (ht : Current.BoundedTwist) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (D T : Finset Site), 5 + a < b → (a : ℝ) ≤ q * ((b : ℝ) - a) →
      (∀ x ∈ T, x ∉ box (b - 1)) → Cost betaChi D T (cubeWall a) C := by
  obtain ⟨C, hC, h⟩ := Angle.uniformCross_ratio ht hq
  refine ⟨Real.exp (2 * C), Real.exp_pos _, fun a b D T hab hr hT => ?_⟩
  have hab' : (5 : ℝ) + a < b := by exact_mod_cast hab
  refine Angle.UniformCross.cost (Angle.uniformCross_swap (h ((b : ℝ) - a) (by linarith) 0 D _ _
    (fun x hx => ?_) fun x hx y hy => ?_)) ?_
  · rw [sub_zero]
    exact (mem_box_norm.mp (Finset.mem_sdiff.mp hx).1).trans hr
  · have h₁ := mem_box_norm.mp (Finset.mem_sdiff.mp hx).1
    have h₂ := not_box (hT y hy)
    have h₃ : (((b - 1 : ℕ) : ℝ)) + 1 = b := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have h₄ := norm_sub_norm_le y x
    linarith
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      hT x hx (box_mono (by omega) (Finset.mem_sdiff.mp hy).1)

/-- Cut a free box at radius b. -/
def piece (b m : ℕ) : Bool → Finset Site := fun s => if s then box b else box m \ box b

def seen (a c m : ℕ) : Bool → Finset Site := fun s => if s then box a else box m \ box (c - 1)

def edge (b : ℕ) : Bool → Finset Site := fun s => if s then cubeWall b else cubeWall (b + 1)

theorem pieces (ha : a < b) (hc : b + 2 < c) (hm : c ≤ m) :
    Family (box m) (piece b m) (seen a c m) (edge b) := by
  have hd : Disjoint (box b) (box m \ box b) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
  constructor
  · rintro (_ | _)
    · exact Finset.sdiff_subset
    · exact box_mono (by omega)
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hd.symm
    · exact hd
    · exact (h rfl).elim
  · rintro (_ | _)
    · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (box_mono (by omega))
    · exact box_mono (by omega)
  · rintro (_ | _)
    · change cubeWall (b + 1) ⊆ box m \ box b
      rw [cubeWall, Nat.add_sub_cancel]
      exact Finset.sdiff_subset_sdiff (box_mono (by omega)) (Finset.Subset.refl _)
    · exact Finset.sdiff_subset
  · rintro (_ | _)
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₁).2 (box_mono (by omega) (Finset.mem_sdiff.mp h₂).1)
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₂).2 (box_mono (by omega) h₁)
  · rintro (_ | _)
    · exact outside_inside _ _
    · exact Finset.inter_subset_left.trans (cube_inside (by omega))

/-- The free law of a finite set of sites. -/
def freeLaw (D : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi D 0 (exterior 0)

/-- A cube and the outside of a larger cube in a free box. -/
theorem split_bound (ha : a < b) (hc : b + 2 < c) (hm : c ≤ m) (hA : 0 < A) (hC : 0 < C)
    (h₁ : Cost betaChi (box b) (box a) (cubeWall b) C)
    (h₂ : Cost betaChi (box m \ box b) (box m \ box (c - 1)) (cubeWall (b + 1)) A)
    {X Y : Observable} (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : DependsOn X (box a : Set Site)) (hy : DependsOn Y (↑(box m \ box (c - 1)) : Set Site)) :
    (∫ σ, |X σ| * |Y σ| ∂(freeLaw (box m)).toMeasure) ≤
      C * A * ((∫ σ, |X σ| ∂(freeLaw (box b)).toMeasure) *
        ∫ σ, |Y σ| ∂(freeLaw (box m \ box b)).toMeasure) := by
  let F := fun s : Bool => if s then X else Y
  let B := fun s : Bool => if s then C else A
  have h := (pieces ha hc hm).bounded_estimate NonGaussian.Threshold.betaChi_pos.le
    ⟨0, origin_mem m⟩ (C := B) (F := F) (by rintro (_ | _) <;> simp [B, hA, hC])
    (by rintro (_ | _); exacts [h₂, h₁]) (by rintro (_ | _); exacts [hY, hX])
    (by rintro (_ | _); exacts [hy, hx])
  simp only [Fintype.prod_bool] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
