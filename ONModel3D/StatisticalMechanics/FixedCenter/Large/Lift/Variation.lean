module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Bound

/-! The square identity completed by the fluctuation of the conditional
magnetization, uniform-phase-diagram/arm/lift.md, (2). The matrix of the
circle system in the hidden plane enters with the shifted vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory MvPolynomial LeeYang PhaseDiagram Projection
open Plane (magnet split)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B ψ : Poly I N}

/-- The conditional quadratic form of the square of the mean minus the second moment. -/
def gap (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (σ : I → Spin N) (x : I → ℝ) : ℝ :=
  (∑ i, x i * magnet a b u v J h σ i) ^ 2 - ∑ i, ∑ j, x i * x j * split a b u v J h σ i j

theorem gap_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (x : I → ℝ) :
    0 ≤ gap a b u v J h σ x := sub_nonneg.mpr (Plane.split_sum_le hJ hh σ x)

/-- The conditional magnetization as a continuous reading. -/
def magnetC (hab : a ≠ b) (S : Poly I N) (i : I) : C(I → Spin N, ℝ) :=
  condition hab S (evC (X (i, a)))

def splitC (hab : a ≠ b) (S : Poly I N) (i j : I) : C(I → Spin N, ℝ) :=
  condition hab S (evC (pairing a b i j))

theorem splitC_comm (hab : a ≠ b) (S : Poly I N) (i j : I) :
    splitC hab S i j = splitC hab S j i := by
  rw [splitC, splitC, pairing_comm]

/-- The mixed form of the conditional matrix with two polynomial vectors. -/
def crossC (hab : a ≠ b) (S : Poly I N) (x y : I → Poly I N) : C(I → Spin N, ℝ) :=
  ∑ i, ∑ j, evC (x i) * evC (y j) * (magnetC hab S i * magnetC hab S j - splitC hab S i j)

theorem crossC_comm (hab : a ≠ b) (S : Poly I N) (x y : I → Poly I N) :
    crossC hab S x y = crossC hab S y x := by
  rw [crossC, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [splitC_comm hab S j i]
  ring

theorem crossC_add (hab : a ≠ b) (S : Poly I N) (x y : I → Poly I N) :
    crossC hab S (x + y) (x + y) =
      crossC hab S x x + 2 * crossC hab S x y + crossC hab S y y := by
  have h : crossC hab S (x + y) (x + y) = crossC hab S x x + crossC hab S x y +
      crossC hab S y x + crossC hab S y y := by
    simp only [crossC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    ring
  rw [h, crossC_comm hab S y x]
  ring

theorem crossC_apply (hab : a ≠ b) (hB : B ∈ visible I a b) (x : I → Poly I N)
    (σ : I → Spin N) : crossC hab (act a u v J h B) x x σ =
      gap a b u v J h σ fun i => ev (x i) σ := by
  simp only [crossC, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
    evC_apply, magnetC, splitC, condition_first hab hB, condition_pairing hab hB]
  rw [gap, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq I]

/-- The reduced divergence of the gradient. -/
def shift (a b : Fin N) (u v : E → I) (J : E → ℝ) (B ψ : Poly I N) (i : I) : Poly I N :=
  reduced a b u v J B (fun i k => pderiv (i, k) ψ) i

omit [Fintype I] in
theorem shift_visible (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b) (i : I) :
    shift a b u v J B ψ i ∈ visible I a b := reduced_visible hB (fun _ _ => visible_pderiv hψ _) i

/-- The field term of the gradient. -/
def source (a b : Fin N) (h : I → ℝ) (ψ : Poly I N) : Poly I N :=
  charge a b h fun i k => pderiv (i, k) ψ

theorem flux_eqC (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b) :
    flux hab (act a u v J h B) ψ = evC (source a b h ψ) -
      ∑ i, magnetC hab (act a u v J h B) i * evC (shift a b u v J B ψ i) := by
  refine ContinuousMap.ext fun σ => ?_
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, evC_apply,
    magnetC, condition_first hab hB]
  exact flux_eq hab hB hψ σ

theorem mass_flux_zero (hab : a ≠ b) (ψ : Poly I N) :
    mass (act a u v J h B) (flux hab (act a u v J h B) ψ) = 0 := by
  have h := mass_flux (u := u) (v := v) (J := J) (h := h) (B := B) hab
    (one_mem (visible I a b)) ψ
  rw [map_one, one_mul] at h
  rw [h]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  rw [Derivation.map_one_eq_zero, zero_mul, mul_zero, total]
  simp only [ev_zero, zero_mul, integral_zero]

/-- The conditional magnetization against the drift. -/
theorem mass_magnet_flux (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b)
    (x : I → ℝ) :
    mass (act a u v J h B) ((∑ j, x j • magnetC hab (act a u v J h B) j) *
        flux hab (act a u v J h B) ψ) =
      -mass (act a u v J h B) (crossC hab (act a u v J h B) (fun i => C (x i))
        (shift a b u v J B ψ)) := by
  let S := act a u v J h B
  let g := shift a b u v J B ψ
  let q := source a b h ψ
  have hw (i : I) (k : Fin N) : pderiv (i, k) ψ ∈ visible I a b := visible_pderiv hψ _
  have h1 (j : I) : total S (X (j, a) * q) = ∑ i, mass S (splitC hab S i j * evC (g i)) := by
    have h := total_second (u := u) (v := v) (J := J) (h := h) hab hB (one_mem (visible I a b)) hw j
    have hz : ∑ i, ∑ k ∈ outside a b, pairing a b i j * (pderiv (i, k) ψ *
        pderiv (i, k) (1 : Poly I N)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        rw [Derivation.map_one_eq_zero, mul_zero, mul_zero]
    rw [hz, one_mul, total_sub, total_sum] at h
    have h0 : total S 0 = 0 := by simp only [total, ev_zero, zero_mul, integral_zero]
    rw [h0, sub_eq_zero] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (mass_condition hab S (shift_visible hB hψ i) (pairing a b i j)).symm
  have h2 : (∑ j, x j • magnetC hab S j) * flux hab S ψ =
      ∑ j, x j • (magnetC hab S j * evC q -
        ∑ i, magnetC hab S i * magnetC hab S j * evC (g i)) := by
    rw [flux_eqC hab hB hψ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_sub, Finset.mul_sum]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    ring
  have h3 : crossC hab S (fun i => C (x i)) g =
      ∑ j, x j • ∑ i, (magnetC hab S i * magnetC hab S j * evC (g i) -
        splitC hab S i j * evC (g i)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [splitC_comm hab S j i]
    refine ContinuousMap.ext fun σ => ?_
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      evC_apply, ev_C, smul_eq_mul]
    ring
  change mass S ((∑ j, x j • magnetC hab S j) * flux hab S ψ) = -mass S (crossC hab S _ g)
  rw [h2, h3, mass_sum, mass_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h4 : mass S (magnetC hab S j * evC q) = total S (X (j, a) * q) :=
    mass_condition hab S (charge_visible hw) (X (j, a))
  rw [map_smul, map_smul, mass_sub, h4, h1, mass_sum, mass_sum]
  simp only [mass_sub, Finset.sum_sub_distrib, smul_eq_mul]
  ring

/-- The square of the drift, with the form of the conditional matrix kept. -/
theorem mass_flux_sq (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b) :
    mass (act a u v J h B) (flux hab (act a u v J h B) ψ ^ 2) =
      mass (act a u v J h B) (rest hab u v J h B ψ) +
        mass (act a u v J h B) (crossC hab (act a u v J h B) (shift a b u v J B ψ)
          (shift a b u v J B ψ)) := by
  let S := act a u v J h B
  let q := source a b h ψ
  let g := shift a b u v J B ψ
  have hw (i : I) (k : Fin N) : pderiv (i, k) ψ ∈ visible I a b := visible_pderiv hψ _
  have hq : q ∈ visible I a b := charge_visible hw
  have hg (i : I) : g i ∈ visible I a b := shift_visible hB hψ i
  have h2 : (2 : Poly I N) ∈ visible I a b := by
    have := (visible I a b).algebraMap_mem 2
    rwa [map_ofNat] at this
  let G : C(I → Spin N, ℝ) := evC (q ^ 2) - ∑ i, magnetC hab S i * evC (2 * q * g i) +
    ∑ i, ∑ j, splitC hab S i j * evC (g i * g j)
  have hG : mass S G = mass S (rest hab u v J h B ψ) := by
    rw [mass_rest hab hB hψ, ← total_square hab hB hψ]
    simp only [G, mass_add, mass_sub, mass_sum, magnetC, splitC]
    simp only [mass_condition hab S (mul_mem (mul_mem h2 hq) (hg _)),
      mass_condition hab S (mul_mem (hg _) (hg _))]
    rw [mass_ev, total_add, total_sub, Finset.mul_sum, total_sum, total_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      change X (i, a) * (2 * q * g i) = 2 * q * (X (i, a) * g i)
      ring
    · exact Finset.sum_congr rfl fun i _ => (total_sum _ _ _).symm
  have hs : flux hab S ψ ^ 2 = G + crossC hab S g g := by
    have e1 : ∑ i, magnetC hab S i * evC (2 * q * g i) =
        2 * evC q * ∑ i, magnetC hab S i * evC (g i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_ofNat]
      ring
    have e2 : crossC hab S g g = (∑ i, magnetC hab S i * evC (g i)) ^ 2 -
        ∑ i, ∑ j, splitC hab S i j * evC (g i * g j) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    simp only [G]
    rw [flux_eqC hab hB hψ, e1, e2, map_pow]
    ring
  change mass S (flux hab S ψ ^ 2) = _
  rw [hs, mass_add, hG]

/-- The completed square. -/
theorem mass_variation (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b)
    (x : I → ℝ) (c : ℝ) :
    mass (act a u v J h B) (crossC hab (act a u v J h B)
        ((fun i => C (x i)) + shift a b u v J B ψ) ((fun i => C (x i)) + shift a b u v J B ψ)) +
        mass (act a u v J h B) (rest hab u v J h B ψ) =
      mass (act a u v J h B) (crossC hab (act a u v J h B) (fun i => C (x i)) (fun i => C (x i))) -
        mass (act a u v J h B)
          ((∑ j, x j • magnetC hab (act a u v J h B) j - ContinuousMap.const _ c) ^ 2) +
        mass (act a u v J h B) ((∑ j, x j • magnetC hab (act a u v J h B) j - ContinuousMap.const _ c -
          flux hab (act a u v J h B) ψ) ^ 2) := by
  let S := act a u v J h B
  let T := ∑ j, x j • magnetC hab S j
  let L := flux hab S ψ
  have h1 : (T - ContinuousMap.const _ c - L) ^ 2 = (T - ContinuousMap.const _ c) ^ 2 - (2 : ℝ) • (T * L) +
      (2 * c) • L + L ^ 2 := by
    refine ContinuousMap.ext fun σ => ?_
    simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply,
      smul_eq_mul]
    ring
  have h2 : mass S (T * L) = _ := mass_magnet_flux (u := u) (v := v) (J := J) (h := h) hab hB hψ x
  have h3 : mass S L = 0 := mass_flux_zero hab ψ
  have h4 : mass S (L ^ 2) = _ := mass_flux_sq (u := u) (v := v) (J := J) (h := h) hab hB hψ
  have h5 (F : C(I → Spin N, ℝ)) : mass S (2 * F) = 2 * mass S F := by
    rw [two_mul, mass_add, two_mul]
  change mass S (crossC hab S _ _) + mass S _ = mass S (crossC hab S _ _) - mass S ((T -
    ContinuousMap.const _ c) ^ 2) + mass S ((T - ContinuousMap.const _ c - L) ^ 2)
  rw [h1, mass_add, mass_add, mass_sub, map_smul, map_smul, h2, h3, h4, crossC_add, mass_add,
    mass_add, h5, smul_eq_mul, smul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
