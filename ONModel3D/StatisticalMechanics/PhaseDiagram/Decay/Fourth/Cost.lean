module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Side
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Star
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Result

/-! The costs of summable/double.md at one dyadic scale: the shell energy of the
lattice Laplacian and the deficit of a larger box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open Infrared (scalarLaplace)
open Radial (lap)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : Normal} {m : ℤ} {k M : ℕ} {B : ℝ}

/-- The kernel of two inserted Laplacians. -/
def inserted (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Site → ℝ :=
  lap (lap (charge i j 1 ν))

/-- The shell energy, summable/laplacian.md (1). -/
def shell (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (k : ℕ) : ℝ :=
  32^k * inserted i j ν (axis (2^k))

/-- A boundary state with summable shell energies. -/
structure Input (β : ℝ) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  state : Threshold.BoundaryState β ν
  ne : i ≠ j
  energy : Summable (shell i j ν)

namespace Input

theorem reflection (I : Input β i j ν) : IsReflectionPositiveState ν.toMeasure :=
  (Current.signed I.state).1

theorem symmetric (I : Input β i j ν) : IsSpinSymmetric ν := (Current.signed I.state).2.1

theorem positive (I : Input β i j ν) (f h k : Site →₀ ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    0 ≤ form i j ν f f h k := Cone.positive I.ne I.state f hh hk

theorem six (I : Input β i j ν) : ∃ C, 0 ≤ C ∧ SixBound i j ν C := by
  obtain ⟨C,hC⟩ := Cone.sixth
  refine ⟨max C 0,le_max_right _ _,fun F g h k g' h' k' hF a b c a' b' c' => ?_⟩
  refine (hC I.ne I.state F hF g h k g' h' k' a b c a' b' c').trans ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ?_ (I.positive _ _ _ hF hF))
  exact Cone.green_nonneg I.state I.ne hF hF

theorem shell_nonneg (I : Input β i j ν) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ shell i j ν k :=
  mul_nonneg (by positivity) ((Energy.base I.state i j).inserted.axis_nonneg (by
    calc 2*1 = 2^1 := rfl
      _ ≤ 2^k := Nat.pow_le_pow_right two_pos hk))

end Input

/-- A lattice window and its mirror image in a box of radius `2 ^ (k + M)`. -/
def Inside (n : Normal) (m : ℤ) (k M : ℕ) (B : ℝ) (u : Site →₀ ℝ) : Prop :=
  (∀ x, |u x| ≤ B * cube (2^(k+M)) x) ∧ ∀ x, |reflect n m u x| ≤ B * cube (2^(k+M)) x

theorem green_smul_right (c : ℝ) (f g : Site →₀ ℝ) :
    green i ν f (c•g) = c * green i ν f g := by rw [green_comm,green_smul,green_comm]

theorem reflect_smul (c : ℝ) (f : Site →₀ ℝ) : reflect n m (c•f) = c • reflect n m f :=
  Finsupp.mapDomain_smul c f

/-- The reflected norm of a starred window. -/
theorem star_cost (I : Input β i j ν) (hn : IsFace n) (hB : 0 < B) (hk : M + 2 ≤ k)
    {P : Site →₀ ℝ} (hP : Inside n m k M B P)
    (hd : Below n (m-2^(k-M)) P ∨ Above n (m+2^(k-M)) P) :
    green i ν ((-(4:ℝ)^k) • scalarLaplace P) (reflect n m ((-(4:ℝ)^k) • scalarLaplace P)) ≤
      729 * 2048^M * B^2 * 32^k * shell i j ν (k-M) := by
  have hc (u : Site →₀ ℝ) (hu : ∀ x, |u x| ≤ B * cube (2^(k+M)) x) (x : Site) :
      |(B⁻¹ • u) x| ≤ cube (2^(k+M)) x := by
    rw [Finsupp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB]
    exact hu x
  have hs : (B⁻¹ • P).support ⊆ P.support := Finsupp.support_smul
  have h2 : (3:ℕ) ≤ 2^(k-M) := (by norm_num : 3 ≤ 2^2).trans
    (Nat.pow_le_pow_right two_pos (by omega))
  have h := star_le I.state (i := i) (j := j) hn h2 (hc P hP.1)
    (m := m) (by rw [reflect_smul]; exact hc _ hP.2) (by
      push_cast
      exact hd.imp (fun h x hx => h x (hs hx)) fun h x hx => h x (hs hx))
  have hl : scalarLaplace (B⁻¹ • P) = B⁻¹ • scalarLaplace P := by
    ext x
    rw [sum_neighbour]
    simp only [Finsupp.smul_apply]
    rw [sum_neighbour]
    simp only [smul_eq_mul,Fin.sum_univ_three]
    ring
  rw [hl,reflect_smul,green_smul,green_smul_right] at h
  rw [reflect_smul,green_smul,green_smul_right]
  have hK : 0 ≤ inserted i j ν (axis (2^(k-M))) :=
    (Energy.base I.state i j).inserted.axis_nonneg (by omega)
  have hr : ((2 * ((2^(k+M) : ℕ) : ℝ) + 1)^6) ≤ 729 * 64^(k+M) := by
    have h1 : (1:ℝ) ≤ 2^(k+M) := one_le_pow₀ one_le_two
    push_cast
    calc _ ≤ (3 * (2:ℝ)^(k+M))^6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm (k+M),pow_mul]; norm_num
  have h3 := h.trans (mul_le_mul_of_nonneg_right hr hK)
  have h4 : green i ν (scalarLaplace P) (reflect n m (scalarLaplace P)) ≤
      B^2 * (729 * 64^(k+M) * inserted i j ν (axis (2^(k-M)))) := by
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg B)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h5 : (-(4:ℝ)^k) * ((-(4:ℝ)^k) * green i ν (scalarLaplace P)
      (reflect n m (scalarLaplace P))) = 16^k * green i ν (scalarLaplace P)
        (reflect n m (scalarLaplace P)) := by
    rw [show (16:ℝ)^k = 4^k * 4^k by rw [← mul_pow]; norm_num]
    ring
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  have e1 : (32:ℝ)^k = 32^(k-M) * 32^M := by rw [← pow_add]; congr 1; omega
  have e2 : (16:ℝ)^k * 64^(k+M) = 32^k * 32^k * 64^M := by
    rw [pow_add,← mul_assoc,← mul_pow,← mul_pow]
    norm_num
  have e3 : (2048:ℝ)^M = 32^M * 64^M := by rw [← mul_pow]; norm_num
  rw [shell,e3]
  calc _ = B^2 * 729 * (16^k * 64^(k+M)) * inserted i j ν (axis (2^(k-M))) := by ring
    _ = B^2 * 729 * (32^k * (32^(k-M) * 32^M) * 64^M) * inserted i j ν (axis (2^(k-M))) := by
        rw [e2]; nth_rewrite 2 [e1]; rfl
    _ = _ := by ring

theorem green_cost {C : ℝ} (hC : ∀ k : ℕ, ∀ f g : Site →₀ ℝ, (∀ x, |f x| ≤ cube (2^k) x) →
      (∀ x, |g x| ≤ cube (2^k) x) → |green i ν f g| ≤ C * 32^k) (hB : 0 < B)
    {f g : Site →₀ ℝ} (hf : ∀ x, |f x| ≤ B * cube (2^k) x) (hg : ∀ x, |g x| ≤ B * cube (2^k) x) :
    |green i ν f g| ≤ B^2 * (C * 32^k) := by
  have hc (u : Site →₀ ℝ) (hu : ∀ x, |u x| ≤ B * cube (2^k) x) (x : Site) :
      |(B⁻¹ • u) x| ≤ cube (2^k) x := by
    rw [Finsupp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB]
    exact hu x
  have h := hC k _ _ (hc f hf) (hc g hg)
  rw [green_smul,green_smul_right,← mul_assoc,abs_mul,abs_of_pos (by positivity)] at h
  have := mul_le_mul_of_nonneg_left h (sq_nonneg B)
  refine le_trans (le_of_eq ?_) this
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
