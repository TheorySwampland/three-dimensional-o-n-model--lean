module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The elementary test bound applies to any representative of the
response. Both representatives agree on the chosen real low-energy mode,
so no norm bound on the original representative enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}

open Real Filter Set
open UniqueCFT.Modular (Cyclic)
open scoped Topology

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω} {z w w' : H} {m N : ℕ}
    {b d e K t : ℝ}

theorem agree (hw : Reads u v F w) (hw' : Reads u v F w')
    (hN : d < N)
    (ha : ∀ R : ℝ, 2 ≤ R → ∃ Y : Row.self M.commutant,
      expect Ω Y.val = 0 ∧ ‖Y‖ ≤ K * R^d ∧ ‖Row.opposite u v Y - z‖ ≤ K * R^(d-(N:ℝ))) :
    (⟪w,z⟫_ℂ).re = (⟪w',z⟫_ℂ).re := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hN)).const_mul K
  rw [mul_zero] at ht
  let Y : ℝ → Row.self M.commutant := fun R => if h : 2 ≤ R then (ha R h).choose else 0
  have hy : Tendsto (fun R => Row.opposite u v (Y R)) atTop (𝓝 z) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ ht)
    filter_upwards [eventually_ge_atTop 2] with R hR
    simpa only [Y,dite_eq_left hR,neg_sub] using (ha R hR).choose_spec.2.2
  have hu (x : H) := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).inner hy)
  exact tendsto_nhds_unique_of_eventuallyEq (hu w) (hu w') (.of_forall fun R =>
    (hw (Y R)).symm.trans (hw' (Y R)))

theorem uniform (hd : 0 < d) (he : 0 < e) (hb : 0 ≤ b) :
    ∃ N : ℕ, d < N ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        {M D A B : VonNeumannAlgebra H} {Ω w z : H} {u : Cyclic M Ω}
        {v : Cyclic M.commutant Ω} {m : ℕ} {P C K : ℝ},
      ‖Ω‖ = 1 → join (join D A) B ≤ M → Growth M Ω D A B (P*t^(-b)) m →
      Form.Triple D A B → 0 ≤ P → chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (C * t^(4*e)) →
      0 ≤ C → Reads u v (Blend.fee D A B Ω) w → 0 ≤ K →
      (∀ R : ℝ, 2 ≤ R → ∃ Y : Row.self M.commutant,
        expect Ω Y.val = 0 ∧ ‖Y‖ ≤ K * R^d ∧ ‖Row.opposite u v Y - z‖ ≤ K * R^(d-(N:ℝ))) →
      |(⟪w,z⟫_ℂ).re| ≤ amount P C K d m * t^e := by
  obtain ⟨N,hN,hc⟩ := cutoff hd he hb
  refine ⟨N,hN,?_⟩
  intro t ht H _ _ _ _ M D A B Ω w z u v m P C K hΩ hi g h hp hq hC hw hK ha
  have hv := ht.1
  obtain ⟨w',hr,hw'⟩ := measured u v hΩ g (by positivity) h hi
  rw [agree hw hw' hN ha]
  exact decay hΩ hi g h hp he hb ht hq hC hw' hr hK ha (hc t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
