module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.MassBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Endpoint

/-! # Lattice slabs at consecutive powers of 256 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

@[simp] theorem s_zero (p : ℕ) : s p 0 = p := by simp [s]

theorem s_succ (p i : ℕ) : s p (i+1) = 256 * s p i := by
  rw [s,s,pow_succ',mul_assoc]

theorem s_pos (hp : 1 ≤ p) (i : ℕ) : 1 ≤ s p i :=
  Nat.mul_pos (pow_pos (by decide) i) hp

theorem s_mono (p : ℕ) : Monotone (s p) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [s_succ]
  omega

theorem fits (hΩ : box (96*s p n) ⊆ Ω) (hi : i ≤ n) {t : ℕ} (ht : t ≤ 96*s p i) :
    box t ⊆ Ω :=
  (Angle.box_le_box (ht.trans (Nat.mul_le_mul_left _ (s_mono p hi)))).trans hΩ

theorem fits_zero (hΩ : box (96*s p n) ⊆ Ω) {t : ℕ} (ht : t ≤ 96*p) : box t ⊆ Ω :=
  fits hΩ (Nat.zero_le n) (by simpa using ht)

/-- The common angular coordinates at each wall carry a different finite measure. -/
def density (o : ↥Ω) (p i : ℕ) : (↥Ω → Circle) → ℝ :=
  mass (induced betaChi o Ω) (layer Ω (s p i)) (inside o (s p i)) (outside o (s p i))

def kernel (o : ↥Ω) (p i : ℕ) : (↥Ω → Circle) → (↥Ω → Circle) → ℝ :=
  link (induced betaChi o Ω) (layer Ω (s p i)) (layer Ω (s p (i+1)))
    (inside o (s p i)) (outside o (s p (i+1)))

def entry (o : ↥Ω) (p : ℕ) (F : (↥Ω → Circle) → ℝ) : (↥Ω → Circle) → ℝ :=
  endpoint (induced betaChi o Ω) (layer Ω p) (outside o p) F

def exit (o : ↥Ω) (p n : ℕ) (G : (↥Ω → Circle) → ℝ) : (↥Ω → Circle) → ℝ :=
  endpoint (induced betaChi o Ω) (layer Ω (s p n)) (inside o (s p n)) G

theorem good_density (o : ↥Ω) (p i : ℕ) : Good (density o p i) :=
  good_mass (good_induced o _) _ (inside_good o _) (outside_good o _)

theorem continuous_kernel (o : ↥Ω) (p i : ℕ) : Continuous (Function.uncurry (kernel o p i)) :=
  link_continuous (good_induced o _) _ _ (inside_good o _) (outside_good o _)

theorem Budget.integral_density (h : Budget C) (o : ↥Ω) (hp : 1 ≤ p)
    (hΩ : box (96*s p n) ⊆ Ω) (hi : i ≤ n) :
    (∫ x, density o p i x ∂XY.product ↥Ω) ≤ C :=
  h.mass_estimate o (s_pos hp i) (fits hΩ hi (by omega))

theorem Budget.kernel_bound (h : Budget C) (hC : 0 ≤ C) (o : ↥Ω) (hp : 1 ≤ p)
    (hΩ : box (96*s p n) ⊆ Ω) (hi : i < n) (x y : ↥Ω → Circle) :
    |kernel o p i x y| ≤ C^2 := by
  rw [kernel,s_succ]
  apply h.link_estimate hC o (s_pos hp i) _ x y
  exact fits (i := i+1) hΩ hi (by rw [s_succ]; omega)

/-- Every relay is an exact finite-volume conditional expectation. -/
theorem chain (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (96*s p n) ⊆ Ω)
    {F G : (↥Ω → Circle) → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (region Ω (box (2*p)) : Set ↥Ω))
    (hG : DependsOn G (region Ω (Ω \ box (96*s p n)) : Set ↥Ω)) :
    Determinant.pair (XY.product ↥Ω) (density o p) (kernel o p) (entry o p F) (exit o p n G) n =
      Twist.average (induced betaChi o Ω) (fun z => F z * G z) := by
  have hscreen (i : ℕ) (hi : i ≤ n) :
      Screens (induced betaChi o Ω) (layer Ω (s p i))
        (region Ω (box (16*s p i))) (region Ω (Ω \ box (16*s p i-1))) :=
    @screens_cube Ω (16*s p i) o (by have := s_pos hp i; omega) (fits hΩ hi (by omega))
  have hfar (i : ℕ) (hi : i ≤ n) :
      DependsOn G (region Ω (Ω \ box (16*s p i-1)) : Set ↥Ω) := by
    refine hG.mono (Finset.coe_subset.mpr (region_mono ?_))
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    have hle := s_mono p hi
    exact Finset.mem_sdiff.mpr ⟨ha,fun hm => hb (Angle.box_le_box (by omega) hm)⟩
  have hd (i : ℕ) (_ : i < n) : Disjoint (layer Ω (s p i)) (layer Ω (s p (i+1))) := by
    rw [s_succ]
    exact layer_disjoint Ω (s_pos hp i)

  have he : entry o p F = endpoint (induced betaChi o Ω) (layer Ω (s p 0))
      (outside o (s p 0)) F := by rw [s_zero]; rfl
  rw [he]
  refine pair_eq (good_induced o Ω) n (fun i => layer Ω (s p i))
    (fun i => inside o (s p i)) (fun i => outside o (s p i))
    (fun _ => inside_good _ _) (fun _ => outside_good _ _) hf hg hd ?_ ?_
  · refine ⟨_,_,@hscreen 0 (Nat.zero_le _),?_,hfar 0 (Nat.zero_le _)⟩
    exact hF.mono (Finset.coe_subset.mpr (region_mono
      (Angle.box_le_box (by rw [s_zero]; omega))))
  · intro i hi
    refine ⟨_,_,@hscreen (i+1) hi,?_,hfar (i+1) hi⟩
    exact region_mono (layer_subset (by rw [s_succ]; omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
