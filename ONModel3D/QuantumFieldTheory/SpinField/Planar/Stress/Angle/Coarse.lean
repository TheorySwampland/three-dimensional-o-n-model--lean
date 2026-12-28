module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-! Pinning a coarse block or two separated unions of blocks. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics Thin

private theorem moved_sub {x c : Site} {S : Finset Site} (hx : x ∈ move c S) :
    x - c ∈ S := by
  rw [← mem_move c (x-c), show c + (x-c) = x by abel]
  exact hx

theorem uniformCross_wall_moved (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ (c : Site) (D S : Finset Site),
      S ⊆ move c (box s) → UniformCross D S (wall s c) C := by
  obtain ⟨C,hC,hinner⟩ := uniformCross_inner_all h
  refine ⟨C,hC,?_⟩
  intro s hs c D S hS
  refine uniformCross_exterior hs (hinner s hs) c D S (wall s c)
    (fun _ hx => moved_sub (hS hx)) ?_
  intro x hx hm
  exact (Finset.mem_sdiff.mp (moved_sub hx)).2
    (box_le_box (by omega : 4*s ≤ 5*s-1) hm)

private theorem block_dist {x i : Site} {s : ℕ} (hx : x ∈ block s i) :
    dist x (center s i) ≤ (s : ℝ) := by
  rw [dist_eq_norm]
  exact Critical.mem_box_norm.mp (moved_sub hx)

theorem uniformCross_blocks (h : Current.BoundedTwist) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 5 ≤ q → ∀ (i₀ : Site) (I J : Finset Site),
      (∀ i ∈ I, ‖i - i₀‖ ≤ a*q) → (∀ i ∈ I, ∀ j ∈ J, q ≤ ‖i - j‖) →
      ∀ s : ℕ, 1 ≤ s → ∀ D : Finset Site, UniformCross D (I.biUnion (block s)) (J.biUnion (block s)) C := by
  obtain ⟨C,hC,hbound⟩ := uniformCross_ratio h (by positivity : 0 ≤ 2*a+1)
  refine ⟨C,hC,?_⟩
  intro q hq i₀ I J hI hJ s hs D
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) s)
  have he (i j : Site) : dist (center s i) (center s j) = (64:ℝ) * s * ‖i-j‖ := by
    simpa only [center,Nat.cast_mul,Nat.cast_ofNat] using
      Critical.contactTile_dist (by omega : 0 < 64*s) i j
  refine hbound (32*q*s) (by linarith) (center s i₀) D _ _ ?_ ?_
  · intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    rw [← dist_eq_norm]
    refine (dist_triangle x (center s i) (center s i₀)).trans ?_
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (hI i hi) (by positivity : (0:ℝ) ≤ 64*s)
    linarith only [block_dist hx,hh,hm,hs']
  · intro x hx y hy
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hy
    rw [← dist_eq_norm,dist_comm y x]
    have hh := mul_le_mul_of_nonneg_left (hJ i hi j hj) (by positivity : (0:ℝ) ≤ 64*s)
    have ht := dist_triangle (center s i) x (center s j)
    rw [he,dist_comm _ x] at ht
    linarith only [block_dist hx,block_dist hy,hh,hm,hs',ht,dist_triangle x y (center s j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
