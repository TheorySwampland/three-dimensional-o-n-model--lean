module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local

/-!
# The tail of a small wall reading on an event at a larger wall
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


open Construction.WallGate

def Remote (C δ : ℝ) (M : ℕ) : Prop :=
  ∀ r s : ℕ, 2 ≤ s → M*s ≤ r → ∀ x ∈ box (2*r), ∀ X : Observable,
    Posterior.Local (3*s) X → ∀ H : Observable, Continuous H →
      DependsOn H (cubeWall (3*r) : Set Site) → (∀ σ, 0 ≤ H σ) → (∀ σ, H σ ≤ 1) →
      (∫ σ, |push x X σ|^2 * H σ ∂(freeCube (3*r)).toMeasure) ≤ C *
        (normMoment (3*s) 2 X * ((∫ σ, H σ ∂(freeCube (3*r)).toMeasure) + δ*s/r))

theorem moved_small (hx : x ∈ box (2*r)) (hr : 64*s ≤ r) :
    move x (box (8*(3*s))) ⊆ box (4*(3*r)) := by
  intro y hy
  have hu : y-x ∈ box (8*(3*s)) := (mem_move x _).mp (by simpa using hy)
  exact Cut.box_subset (by omega : 8*(3*s)+2*r ≤ 4*(3*r)) (by simpa using add_mem hu hx)

theorem wall_far (hx : x ∈ box (2*r)) (hr : 64*s ≤ r) :
    cubeWall (3*r) ⊆ Positive.Exterior.far (box (4*(3*r))) x (3*s) := by
  intro y hy
  have h := Finset.mem_sdiff.mp hy
  refine Finset.mem_sdiff.mpr ⟨Cut.box_subset (by omega) h.1, fun hm => h.2 ?_⟩
  have hu : y-x ∈ box (8*(3*s)) := (mem_move x _).mp (by simpa using hm)
  have hh : 0 < r := Nat.pos_of_ne_zero (by intro he; subst r; exact h.2 h.1)
  exact Cut.box_subset (by omega : 8*(3*s)+2*r ≤ 3*r-1) (by simpa using add_mem hu hx)

theorem wall_far_dist (hx : x ∈ box (2*r)) (hy : y ∈ cubeWall (3*r)) :
    ((r/2 : ℕ) : ℝ) ≤ ‖y-x‖ := by
  have h := Finset.mem_sdiff.mp hy
  have hh : 0 < r := Nat.pos_of_ne_zero (by intro he; subst r; exact h.2 h.1)
  by_contra! hu
  have hm : y-x ∈ box (r/2) := mem_box_norm.mpr hu.le
  exact h.2 (Cut.box_subset (by omega : r/2+2*r ≤ 3*r-1) (by simpa using add_mem hm hx))

theorem hole_error {η δ : ℝ} (hs : 2 ≤ s) (hr : 64*s ≤ r) (h : 312*η^2 ≤ δ) :
    8*η^2 * ((4*(↑(3*s:ℕ):ℝ)+1)/(↑(r/2:ℕ):ℝ)) ≤ δ*s/r := by
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have h₂ : (r:ℝ) ≤ 3*(↑(r/2:ℕ):ℝ) := by exact_mod_cast (by omega : r ≤ 3*(r/2))
  have h₃ : (0:ℝ) < (↑(r/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < r/2)
  have h₄ : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ h₃ h₄]
  calc
    _ ≤ 8*η^2 * (13*(s:ℝ)) * (3*(↑(r/2:ℕ):ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)) h₂
        h₄.le (by positivity)
    _ = 312*η^2 * s * (↑(r/2:ℕ):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) h₃.le

theorem remote_of_twist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, 64 ≤ M ∧ Remote C δ M := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨A,hA,ha⟩ := Positive.Exterior.outer_cost ht
  refine ⟨C*A, mul_pos hC hA, ?_⟩
  intro δ hδ
  let η := min (1/4) (Real.sqrt (δ/312))
  have hη : 0 < η := by unfold η; positivity
  have hsη : 312*η^2 ≤ δ := by
    have hu := pow_le_pow_left₀ hη.le (min_le_right (1/4) (Real.sqrt (δ/312))) 2
    rw [Real.sq_sqrt (by positivity)] at hu
    linarith only [hu]
  obtain ⟨N,hN,he⟩ := event_hole (Thin.smallCross ht) hη (min_le_left _ _)
  refine ⟨64*N, Nat.le_mul_of_pos_right _ hN, ?_⟩
  intro r s hs hr x hx X hX H hh hl hn hu
  have hm : 64*s ≤ r := (Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ hN)).trans hr
  have hr' : N * (4*(3*s)+1) < r/2 := by
    have h := Nat.mul_le_mul_left N (by omega : 4*(3*s)+1 ≤ 13*s)
    have h₁ : 64*(N*s) ≤ r := by simpa only [Nat.mul_assoc] using hr
    have hp : 0 < N*s := Nat.mul_pos hN (by omega)
    rw [show N*(13*s) = 13*(N*s) by ring] at h
    omega
  let D := box (4*(3*r))
  have hh' := he (r/2) (3*s) hr' D (cubeWall (3*r)) x
    (Cut.box_subset (by omega) hx) (Finset.sdiff_subset.trans (Cut.box_subset (by omega)))
    (fun _ hy => wall_far_dist hx hy) H hh hl hn hu
  have hp := Positive.Exterior.two hC hA (by omega : 1 ≤ 3*s)
    (moved_small hx hm) (hc _ (by omega)) (ha _ (by omega) D x)
    (hX.magnitude 2).bounded (hX.magnitude 2).depends (.of_continuous hh)
    (hl.mono (Finset.coe_subset.mpr (wall_far hx hm)))
  simp only [magnitude, abs_pow, abs_abs, abs_of_nonneg (hn _)] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (normMoment_nonneg (3*s) 2 X)) (mul_pos hC hA).le)
  exact hh'.trans (add_le_add le_rfl (hole_error hs hm hsη))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
