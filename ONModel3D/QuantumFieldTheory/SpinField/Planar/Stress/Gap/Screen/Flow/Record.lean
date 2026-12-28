module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bounded

/-!
# The same estimate at a finite record, with the exact record dependence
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

theorem record_square (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ V : ℝ, 0 < V ∧ ∀ A R, Record ν R A → ∀ r : ℕ, r ≤ R → 0 < r → SquareAt (V*A^2) r := by
  obtain ⟨n,C,P,hc⟩ := costs ht
  obtain ⟨F,hF,htf⟩ := record_transfer hν ht
  have hC := hc.pos
  let L := 27*C*F
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨U,hU,hu⟩ := remote_of_twist ht
  let δ := 1 / (4*256*4000000*U)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : 2*256*4000000*U*δ ≤ 1/2 := le_of_eq (by unfold δ; field_simp; ring)
  obtain ⟨M,hM,hm⟩ := hu δ hδ
  let q := 2*(M:ℝ)
  have hq : 0 < q := by unfold q; positivity
  let D := L*q/δ
  have hD : 0 < D := by unfold D; positivity
  have hd : L*q ≤ D*δ := le_of_eq (div_mul_cancel₀ _ hδ.ne').symm
  obtain ⟨T,hT,hinit⟩ := initial (M*n)
  let V := max T (2 * (D^2 + cost C L q))
  have hV : 0 < V := hT.trans_le (le_max_left _ _)
  have hv : D^2 + cost C L q ≤ V / 2 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_max_right _ _
  refine ⟨V,hV,?_⟩
  intro A R ha
  have hp := zero_lt_one.trans_le ha.1
  have hb := htf R A ha
  have hfirst (s : ℕ) (hs : n ≤ s) (h : s ≤ R) : FirstAt (L*A) s := by
    intro i a hd
    have hh : Predictions s (F*A) := fun t ht j => hb t (ht.trans h) j
    simpa only [L, mul_assoc] using first hc hh (mul_pos hF hp) hs i hd
  have hds : L*A*q ≤ D*A*δ := by
    have h := mul_le_mul_of_nonneg_right hd hp.le
    rw [mul_right_comm L A q, mul_right_comm D A δ]
    exact h
  have hvs : (D*A)^2 + cost C (L*A) q ≤ V*A^2/2 := by
    calc
      _ = (D^2 + cost C L q) * A^2 := by unfold cost; ring
      _ ≤ V/2 * A^2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by ring
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrR hr
    rcases le_total r (M*n) with h | h
    · exact (hinit _ hr h).mono ((le_max_left _ _).trans
        (le_mul_of_one_le_right hV.le (one_le_pow₀ ha.1)))
    obtain ⟨hs,hh,hu,hl,hq⟩ := scales hc.lower hM h
    exact upgrade hc hm hU (mul_pos hV (pow_pos hp 2)) (mul_pos hL hp) hδ (mul_pos hD hp)
      hsmall hds hvs (ih _ hl (by omega) (by have := hc.lower; omega))
      (hfirst _ hs (by omega)) (hfirst _ (by omega) hrR) (hc.lower.trans hs) hs hh hu hq


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
