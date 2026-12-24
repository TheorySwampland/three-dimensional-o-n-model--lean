module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Basic

/-! The family of 426 orthogonal planes. Its joint turn is the first structure
of the quaternion pair, and all planes have the same curvature,
continuity/smooth-charge.md, lines 125–139. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

/-- The plane of two consecutive coordinates. -/
def family (hN : 852 ≤ N.val) : Plane.Family N (Fin 426) where
  first l := ⟨2 * l.val, by omega⟩
  second l := ⟨2 * l.val + 1, by omega⟩
  ne l h := by
    have := congrArg Fin.val h
    simp at this
  separate l m h := by
    have hv : l.val ≠ m.val := fun he => h (Fin.ext he)
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
    all_goals
      have := congrArg Fin.val he
      simp only at this
      omega

/-- A sum over the paired coordinates. -/
theorem sum_paired (hN : 852 ≤ N.val) {g : Fin N → ℝ} (hg : ∀ c : Fin N, ¬c.val < 852 → g c = 0) :
    ∑ c, g c = ∑ l, (g ((family hN).first l) + g ((family hN).second l)) := by
  let e : Fin 426 × Fin 2 → Fin N := fun x => ⟨2 * x.1.val + x.2.val, by omega⟩
  have he : Function.Injective e := by
    intro x y h
    have hv := congrArg Fin.val h
    change 2 * x.1.val + x.2.val = 2 * y.1.val + y.2.val at hv
    have h1 : x.1.val = y.1.val := by omega
    have h2 : x.2.val = y.2.val := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have h0 : ∀ c ∉ Set.range e, g c = 0 := by
    intro c hc
    refine hg c fun hlt => hc ⟨(⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩), Fin.ext ?_⟩
    change 2 * (c.val / 2) + c.val % 2 = c.val
    omega
  rw [← Fintype.sum_of_injective e he (fun x => g (e x)) g h0 fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two]
  rfl

theorem planes_first (hN : 852 ≤ N.val) (l : Fin 426) (x : SpinSpace N) :
    (planes hN).turn.op x ((family hN).first l) = -x ((family hN).second l) := by
  have hl : ((family hN).first l).val < 852 := by change 2 * l.val < 852; omega
  have hs : (planes hN).sign ((family hN).first l) = -1 := by
    change (if 2 * l.val < 852 then if (2 * l.val) % 2 = 0 then (-1:ℝ) else 1 else 0) = -1
    rw [ite_eq_left (show 2 * l.val < 852 by omega), ite_eq_left (by omega)]
  have hw : (planes hN).swap ((family hN).first l) = (family hN).second l := by
    ext
    rw [planes_val hN hl]
    change (if (2 * l.val) % 2 = 0 then 2 * l.val + 1 else 2 * l.val - 1) = 2 * l.val + 1
    rw [ite_eq_left (by omega)]
  rw [Pairing.turn_op, hs, hw, neg_one_mul]

theorem planes_second (hN : 852 ≤ N.val) (l : Fin 426) (x : SpinSpace N) :
    (planes hN).turn.op x ((family hN).second l) = x ((family hN).first l) := by
  have hl : ((family hN).second l).val < 852 := by change 2 * l.val + 1 < 852; omega
  have hs : (planes hN).sign ((family hN).second l) = 1 := by
    change (if 2 * l.val + 1 < 852 then if (2 * l.val + 1) % 2 = 0 then (-1:ℝ) else 1 else 0) = 1
    rw [ite_eq_left (show 2 * l.val + 1 < 852 by omega), ite_eq_right (by omega)]
  have hw : (planes hN).swap ((family hN).second l) = (family hN).first l := by
    ext
    rw [planes_val hN hl]
    change (if (2 * l.val + 1) % 2 = 0 then 2 * l.val + 1 + 1 else 2 * l.val + 1 - 1) = 2 * l.val
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [Pairing.turn_op, hs, hw, one_mul]

theorem planes_outside (hN : 852 ≤ N.val) {c : Fin N} (hc : ¬c.val < 852) (x : SpinSpace N) :
    (planes hN).turn.op x c = 0 := by
  have hs : (planes hN).sign c = 0 := ite_eq_right hc
  rw [Pairing.turn_op, hs, zero_mul]

theorem planes_link (hN : 852 ≤ N.val) (t : ℂ) (s u : Spin N) :
    (planes hN).turn.link t s.val u.val - (⟪s.val, u.val⟫_ℝ : ℂ) =
      ∑ l, ((Complex.cosh t - 1) * (contact ((family hN).first l) ((family hN).second l) s u : ℂ) +
        Complex.I * Complex.sinh t * (wedge ((family hN).first l) ((family hN).second l) s u : ℂ)) := by
  have h1 : ⟪(planes hN).turn.op s.val, (planes hN).turn.op u.val⟫_ℝ =
      ∑ l, contact ((family hN).first l) ((family hN).second l) s u := by
    rw [Pairing.inner_eq_sum, sum_paired hN fun c hc => by rw [planes_outside hN hc, zero_mul]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [planes_first, planes_first, planes_second, planes_second, contact]
    ring
  have h2 : ⟪s.val, (planes hN).turn.op u.val⟫_ℝ =
      -∑ l, wedge ((family hN).first l) ((family hN).second l) s u := by
    rw [Pairing.inner_eq_sum, sum_paired hN fun c hc => by rw [planes_outside hN hc, mul_zero],
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [planes_first, planes_second, wedge]
    ring
  rw [Turn.link, h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

theorem familyRatio_prism (hN : 852 ≤ N.val) (hβ : 0 ≤ β) (M m : ℕ) [NeZero M]
    (h : ZMod M × ZMod M → ℝ) :
    Real.log (Plane.familyRatio (family hN) Prod.fst (target (prismMap (m+2) M)) (fun _ => β)
      (action β (prismMap (m+2) M)) fun _ => lateralTable h) =
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) 0 (sectionPotential N β M)) m) := by
  have hQ (σ : ZMod (m+2) × ZMod M × ZMod M → Spin N) :
      ∑ l, twist Prod.fst (target (prismMap (m+2) M)) (fun _ => β) ((family hN).first l)
        ((family hN).second l) (lateralTable h) σ =
      ∑ k, β * ∑ x, ((planes hN).turn.link (h x : ℂ) (σ (k, x)).val (σ (k+1, x)).val -
        (⟪(σ (k, x)).val, (σ (k+1, x)).val⟫_ℝ : ℂ)) := by
    simp only [twist_time]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => (planes_link hN _ _ _).symm
  rw [Plane.familyRatio, integral_prism hβ (planes hN).turn M m h _ hQ, Complex.ofReal_re,
    partition_prism hβ (planes hN).turn M m]
  exact Real.log_div (cycle_pos hβ _ _ _ m).ne' (cycle_pos hβ _ _ _ m).ne'

section Permutation

variable {T : Type} [AddCommGroup T] [Fintype T]

theorem mean_rotated (β : ℝ) (p : Site →+ T) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (F : (T → Spin N) → ℝ) :
    mean (action β p) (fun σ => F (rotateLayer (fun _ => U) σ)) = mean (action β p) F := by
  have ha (σ : T → Spin N) : action β p (rotateLayer (fun _ => U) σ) = action β p σ := by
    unfold action torusEnergy
    simp only [rotateLayer_apply, U.inner_map_map]
  unfold mean
  congr 1
  rw [← (rotateLayer_preserving fun _ : T => U).integral_comp
    (rotateLayer fun _ => U).measurableEmbedding (fun σ => F σ * Real.exp (action β p σ))]
  simp only [ha]

theorem exists_permutation {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin N), π i = a ∧ π j = b := by
  let σ := Equiv.swap i a
  have h1 : σ i = a := Equiv.swap_apply_left i a
  have h2 : σ j ≠ a := fun h => hij (σ.injective (h1.trans h.symm))
  refine ⟨σ.trans (Equiv.swap (σ j) b), ?_, ?_⟩
  · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2.symm hab]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- All planes of two coordinates have the same curvature. -/
theorem torusCurvature_plane (β : ℝ) (p : Site →+ T) {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b)
    (t : T × Fin 3 → ℝ) : torusCurvature β p a b t = torusCurvature β p i j t := by
  obtain ⟨π, hi, hj⟩ := exists_permutation hij hab
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  have hU (x : SpinSpace N) (c : Fin N) : U x (π c) = x c := by
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    change x (π.symm (π c)) = x c
    rw [π.symm_apply_apply]
  have h1 (σ : T → Spin N) : cost Prod.fst (target p) (fun _ => β) a b t
      (rotateLayer (fun _ => U) σ) = cost Prod.fst (target p) (fun _ => β) i j t σ := by
    unfold cost contact
    simp only [rotateLayer_apply, ← hi, ← hj, hU]
  have h2 (σ : T → Spin N) : flow Prod.fst (target p) (fun _ => β) a b t
      (rotateLayer (fun _ => U) σ) = flow Prod.fst (target p) (fun _ => β) i j t σ := by
    unfold flow wedge
    simp only [rotateLayer_apply, ← hi, ← hj, hU]
  rw [torusCurvature, curvature, ← mean_rotated β p U (cost _ _ _ _ _ _),
    ← mean_rotated β p U (fun σ => (flow _ _ _ _ _ _ σ)^2)]
  simp only [h1, h2]
  rfl

end Permutation

/-- The curvature of the common table of 426 planes bounds the growth of the
layers. -/
theorem curvature_cycle_le (hN : 852 ≤ N.val) (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M m : ℕ)
    [NeZero M] (h : ZMod M × ZMod M → ℝ) :
    213 * torusCurvature β (prismMap (m+2) M) i j (lateralTable h) ≤
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) 0 (sectionPotential N β M)) m) := by
  have hc := Plane.torus_sum_curvature_le (family hN) hβ (prismMap (m+2) M)
    (fun _ => lateralTable h) i
  rw [familyRatio_prism hN hβ M m h] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [Finset.sum_congr rfl fun l _ => torusCurvature_plane β (prismMap (m+2) M) hij
    ((family hN).ne l) (lateralTable h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
