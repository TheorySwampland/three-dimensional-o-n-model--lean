module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-!
# Two crossings for readings of even degree

A reading which is even in each color, after its mean is removed, and a reading
which is odd in each color lose more than one power of the radius. The bound is
in terms of the first absolute moment on both sides.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment

open Critical NonGaussian Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r s : ℕ}
    {σ C K p : ℝ}

theorem centered_wall (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hs : r + 1 ≤ s) :
    prediction (centered ν (wall (r+1) X)) s = prediction (centered ν X) s := by
  have he : (∫ τ, wall (r+1) X τ ∂ν.toMeasure) = ∫ τ, X τ ∂ν.toMeasure :=
    (integral_update_of_gibbs (free_isGibbs hν) (box r) (hX.integrable ν)).symm
  have hc : centered ν (wall (r+1) X) = gibbsAverage (box r) (centered ν X) := by
    funext ω
    change wall (r+1) X ω - _ = ∫ τ, (X τ - _) ∂_
    rw [he, integral_sub (hX.integrable _) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    rfl
  have hb := bounded_centered (ν := ν) hX
  rw [hc, prediction_wall (hb.gibbsAverage _).1, prediction_wall hb.1,
    gibbsAverage_tower (Critical.Cut.box_subset (by omega)) hb]

theorem cross_gain (hν : IsFreeBoundaryState betaChi ν) (h : Thin.PowerOne σ C K)
    (hC : 0 < C) (hp : p ≤ 2*σ) :
    ∃ U : ℝ, 0 < U ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ R : ℕ, SupGain ν cross p U k R := by
  obtain ⟨k, hk⟩ := exists_nat_ge K
  refine ⟨(2*C)^2, by positivity, max k 2, by omega, 1, fun r hr X hX W hW s hs => ?_⟩
  have hr₁ : 0 < r := hr
  have hrs : r < s := by
    have := Nat.mul_le_mul_right r (le_max_right k 2)
    omega
  have hs₀ : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hW₀ : 0 ≤ W := (abs_nonneg _).trans (hW (exterior 0))
  have hc : centered ν X = X := funext fun ω => by
    simp only [centered, hX.colored.mean hν, sub_zero]
  have hk' : K * r ≤ s := (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r)).trans
    (by exact_mod_cast (Nat.mul_le_mul_right r (le_max_left k 2)).trans hs)
  rw [hc]
  refine (hX.colored.bounded h hC.le hX.bounded hX.local_ hW hr hrs hk').trans
    (mul_le_mul_of_nonneg_right ?_ hW₀)
  have ht : 0 < (r:ℝ)/s := by positivity
  rw [← mul_assoc, mul_pow, ← Real.rpow_two (((r:ℝ)/s)^σ), ← Real.rpow_mul ht.le, mul_comm σ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht
    ((div_le_one hs₀).mpr (Nat.cast_le.mpr hrs.le)) hp) (by positivity)

theorem even_gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (ho : Thin.PowerOne σ C K) (hc : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C) (hK : 0 < K) (hp₀ : 0 < p) (hp : p ≤ 2*σ) :
    ∃ U : ℝ, 0 < U ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ R : ℕ, SupGain ν 1 p U k R := by
  obtain ⟨V, hV, k, hk⟩ := Even.signedBounded_of_power hν ho hc hσ hC hK hp
  obtain ⟨D, hD, hT⟩ := Shell.transfers hν ht hp₀.le
  let m := max k 1
  have hm : 1 ≤ m := le_max_right _ _
  obtain ⟨R, hR⟩ := eventually_atTop.mp hT
  refine ⟨D * ((2*m:ℕ):ℝ)^p * (2 + V), by positivity, 4*m, by omega, max R 1,
    fun r hr X hX W hW s hs => ?_⟩
  have hr₁ : 1 ≤ r := le_of_max_le_right hr
  have hW₀ : 0 ≤ W := (abs_nonneg _).trans (hW (exterior 0))
  let Y := wall (r+1) X
  let q := m*(r+1)
  have hq : r + 1 ≤ q := Nat.le_mul_of_pos_left _ hm
  have hq' : q ≤ 2*m*r := by
    calc
      m*(r+1) ≤ m*(2*r) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*m*r := by ring
  have hs' : 2*q ≤ s := by
    refine le_trans ?_ hs
    calc
      2*q ≤ 2*(2*m*r) := Nat.mul_le_mul_left _ hq'
      _ = 4*m*r := by ring
  have hY : IsBoundedObservable Y := hX.bounded.gibbsAverage _
  have hY' : Continuous Y := continuous_gibbsAverage hX.bounded hX.local_
  have hl : DependsOn Y (box (r+1) : Set Site) :=
    (wall_dependsOn (Nat.succ_pos r) hX.bounded.1 (hX.local_.mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (Nat.le_succ r))))).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hg : Even.Signed Y :=
    (colored_internal.mp (hX.colored.update hX.bounded.1 (r+1))).signed
  have hb (ω) : |Y ω| ≤ W := by
    simpa only [Y, wall, gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := X)
        (μ := (updateLaw betaChi (box (r+1-1)) ω).toMeasure)
        (C := W) (Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (hW τ))
  have hm₁ : |∫ τ, Y τ ∂ν.toMeasure| ≤ W := by
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := Y) (μ := ν.toMeasure)
        (C := W) (Eventually.of_forall fun τ => (Real.norm_eq_abs (Y τ)).le.trans (hb τ))
  have hcb (ω) : |centered ν Y ω| ≤ 2*W := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb ω) hm₁)
  have hcl : DependsOn (centered ν Y) (box q : Set Site) := fun _ _ he =>
    congrArg (· - _) (hl fun x hx => he x (Critical.Cut.box_subset hq hx))
  have hkq : k*(r+1) ≤ q := Nat.mul_le_mul_right _ (le_max_left k 1)
  have hh := hR q (((le_of_max_le_left hr).trans (Nat.le_succ r)).trans hq) s hs' (centered ν Y)
    (bounded_centered hY) hcl (V * ((r+1:ℕ):ℝ)^p * W) (by positivity) (fun h h₁ _ => by
      have h₀ : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
      have hkh : k*(r+1) ≤ h := hkq.trans ((Nat.le_mul_of_pos_left q two_pos).trans h₁)
      refine (mul_le_mul_of_nonneg_left (hk (r+1) (by omega) Y hY' hl hg W hb h hkh)
        (Real.rpow_nonneg h₀.le p)).trans_eq ?_
      rw [Real.div_rpow (by positivity) h₀.le]
      field_simp)
  have hs₀ : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr₁
  have h₁ : (q:ℝ)^p ≤ ((2*m:ℕ):ℝ)^p * (r:ℝ)^p := by
    rw [← Real.mul_rpow (by positivity) hr₀.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq') hp₀.le
  have h₂ : ((r+1:ℕ):ℝ)^p ≤ ((2*m:ℕ):ℝ)^p * (r:ℝ)^p :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) hp₀.le).trans h₁
  rw [← centered_wall hν hX.bounded (show r+1 ≤ s by omega)]
  have h₃ := prediction_le_sup (bounded_centered (ν := ν) hY) hcb q
  have h₄ : (s:ℝ)^p * prediction (centered ν Y) s ≤
      D * (((2*m:ℕ):ℝ)^p * (r:ℝ)^p * (2*W) + V * (((2*m:ℕ):ℝ)^p * (r:ℝ)^p) * W) := by
    refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul h₁ h₃ (prediction_nonneg _ _) (by positivity)) ?_) hD.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hV.le) hW₀
  rw [Real.div_rpow hr₀.le hs₀.le]
  have hs₁ : (0:ℝ) < (s:ℝ)^p := Real.rpow_pos_of_pos hs₀ p
  refine le_of_mul_le_mul_left (h₄.trans_eq ?_) hs₁
  field_simp

/-- Centered readings of even total degree lose more than one power. -/
theorem gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ g C : ℝ, 1 < g ∧ 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box r : Set Site) → (Fold.Internal X ∨ Sign.Crossed X) → ∀ s : ℕ, r ≤ s →
        prediction (centered ν X) s ≤ C * ((r:ℝ)/s)^g * prediction X r := by
  obtain ⟨σ, C, K, hσ, hC, hK, ho, hc⟩ := Thin.power ht
  have hσ₀ : 0 < σ := by linarith only [hσ]
  have hg : σ + 1/2 < 2*σ := by linarith only [hσ]
  have hg₀ : 0 < σ + 1/2 := by linarith only [hσ]
  obtain ⟨U, hU, k, hk, R, h₁⟩ := even_gain hν ht ho hc hσ₀ hC hK hg₀ hg.le
  obtain ⟨V, hV, l, hl, L, h₂⟩ := cross_gain (p := σ + 1/2) hν ho hC hg.le
  obtain ⟨A, hA, N, hN⟩ := h₁.first (fun _ => .inl rfl) hν ht ho hσ₀ hg₀ hg hU hk
  obtain ⟨B, hB, M, hM⟩ := h₂.first cross_unit hν ht ho hσ₀ hg₀ hg hV hl
  refine ⟨σ + 1/2, max A B, by linarith only [hσ], lt_max_of_lt_left hA, ?_⟩
  filter_upwards [eventually_ge_atTop (max N M)] with r hr X hX hs hi s hrs
  have hw : 0 ≤ ((r:ℝ)/s)^(σ+1/2) := by positivity
  rcases hi with hi | hi
  · exact (hN r (le_of_max_le_left hr) X ⟨hX, hs, colored_internal.mpr hi⟩ s hrs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A B) hw)
        (prediction_nonneg X r))
  · exact (hM r (le_of_max_le_right hr) X ⟨hX, hs, colored_crossed.mpr hi⟩ s hrs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A B) hw)
        (prediction_nonneg X r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment
end
