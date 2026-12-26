module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Record
import Mathlib.Tactic

/-! The block test from Moderate.Record.high_le with the old observations
charged before taking a uniform upper bound. Keeping this sum permits
different gains for the ordinary and second harmonic probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Record
open Domination (block)

variable {N : ℕ+} {k : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {S : Set (Spin N → ℝ)} {C r δ p b m n l : ℝ} {A : Type} [TopologicalSpace A] [CompactSpace A]
  [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {ρ : Measure A}
  [IsProbabilityMeasure ρ] {s : A → ℝ} {F G : Spin N → ℝ} {R : ℕ} {ι : Type} [Fintype ι]
  [DecidableEq ι] {f : ι → A → (DyadicTorus k → Spin N) → ℝ}


local notation "Ω" => (DyadicTorus k → Spin N)
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

theorem high_expense (hν : Regular ν S C r) (hC : 0 < C) (hs : Fair ρ s) (hf : Kernel ρ f)
    (hlow : ∀ i a ω, bottom ≤ f i a ω) (hF : F ∈ S) (hR : 0 < R)
    (hl : l = (8 * (R : ℝ))⁻¹) :
    ∑ y, gap ν ρ f Finset.univ (local_difference F R y) 0 ≤
      256 * (C + 4) * bottom⁻¹ * R ^ 2 * expense ν ρ f (Sum.elim f (probe s l F)) := by
  have hc0 : 0 < bottom := Real.exp_pos _
  have hc1 := bottom_le
  classical
  have hcF := hν.continuous F hF
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l ≤ 8⁻¹ := by
    rw [hl]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hlR : l ^ 2 * (64 * (R : ℝ) ^ 2) = 1 := by
    rw [hl]
    field_simp
    norm_num
  have hlF (t : Spin N) : |l * F t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hl0]
    have h1 := mul_le_mul hl1 (hν.bound F hF t) (abs_nonneg _) (by norm_num)
    linarith
  have hg := kernel_probe (T := DyadicTorus k) hs hcF hlF
  have he := hf.sum hg
  let n : ι ⊕ DyadicTorus k → (DyadicTorus k → Spin N) → ℝ :=
    Sum.elim (fun _ _ => 0) fun t ω => l * F (ω t)
  let M : DyadicTorus k → ι ⊕ DyadicTorus k → ℝ := fun y => Sum.elim (fun _ => 0) (defect R y)
  have hn (i : ι ⊕ DyadicTorus k) : Continuous (n i) := by
    cases i
    exacts [continuous_const, continuous_const.mul (continuous_site hcF _)]
  have hnew (P : ι ⊕ DyadicTorus k → Prop) (hP : ∀ t, P (.inr t)) (i) (hi : i ∈ newer ι _) :
      P i := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
    exact hP t
  have hco (y : DyadicTorus k) : combine (newer ι (DyadicTorus k)) M n y =
      fun ω => 0 + l * local_difference F R y ω := by
    funext ω
    rw [combine, Finset.sum_map, local_difference, ← sum_defect (R := R) (fun x => F (ω x)) y,
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [M, n, Function.Embedding.coeFn_mk, Sum.elim_inr]
    ring
  have hp := he.probe_le (μ := ν) (J₀ := newer ι (DyadicTorus k)) (S := older ι (DyadicTorus k))
    (m := n) (c := bottom) (C₁ := C) (C₂ := 4) hs (disjoint_newer _ _) (newer_union _ _) hc0
    (fun i a ω => by
      cases i
      exacts [hlow _ a ω, hc1.trans (probe_ge hs hlF _ a ω)])
    (hnew _ fun t a ω => rfl) (hnew _ fun t ω => (hlF _).trans (by norm_num)) hn M (by linarith)
    (fun w => by
      have h1 (ω : DyadicTorus k → Spin N) : ∑ i ∈ newer ι (DyadicTorus k),
          (∑ y, w y * M y i) * n i ω = ∑ y, (l * w y) * (F (ω y) - block R (fun x => F (ω x)) y) := by
        rw [Finset.sum_map]
        simp only [M, n, Function.Embedding.coeFn_mk, Sum.elim_inr, Finset.sum_mul,
          ← sum_defect (R := R) (fun x => F (ω x)), Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => by ring
      simp only [h1]
      refine (hν.high hC hF hR fun y => l * w y).trans (Real.exp_le_exp.mpr ?_)
      simp only [mul_pow, ← Finset.mul_sum]
      have h2 : C * (9 * (R : ℝ) ^ 2) * (l ^ 2 * ∑ y, w y ^ 2) =
          C * (9 / 64) * (l ^ 2 * (64 * (R : ℝ) ^ 2)) * ∑ y, w y ^ 2 := by ring
      rw [h2, hlR, mul_one]
      have h3 : 0 ≤ ∑ y, w y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      gcongr
      linarith)
    fun w => by
      rw [Finset.sum_map]
      exact defect_norm_le hR w
  have h4 : ∫ x, evidence ν (Sum.elim f (probe s l F)) (older ι (DyadicTorus k)) x *
      ∑ y, post ν (Sum.elim f (probe s l F)) (older ι (DyadicTorus k))
        (combine (newer ι (DyadicTorus k)) M n y) x ^ 2 ∂(Measure.pi fun _ => ρ) =
          l ^ 2 * ∑ y, gap ν ρ f Finset.univ (local_difference F R y) 0 := by
    have hd (y : DyadicTorus k) := continuous_difference (N := N) hcF R y
    have h5 (y : DyadicTorus k) := he.gap_affine (μ := ν) (J := older ι (DyadicTorus k)) (hd y) 0 l 0
    simp only [mul_zero, add_zero] at h5
    have h10 (y : DyadicTorus k) : l ^ 2 * gap ν ρ f Finset.univ (local_difference F R y) 0 =
        ∫ x, evidence ν (Sum.elim f (probe s l F)) (older ι (DyadicTorus k)) x *
          post ν (Sum.elim f (probe s l F)) (older ι (DyadicTorus k))
            (fun ω => 0 + l * local_difference F R y ω) x ^ 2 ∂(Measure.pi fun _ => ρ) := by
      rw [← gap_sum (g := probe s l F) hf (hd y), ← h5 y, gap]
      simp only [sub_zero]
    simp only [Finset.mul_sum, h10, hco]
    refine integral_finsetSum _ fun y _ => ?_
    have h6 := he.gap_integrable (μ := ν) (J := older ι (DyadicTorus k))
      (G := fun ω => 0 + l * local_difference F R y ω)
        (continuous_const.add ((hd y).const_mul l)) 0
    simpa only [sub_zero] using h6
  rw [h4, Finset.sum_map] at hp
  have h9 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 64 * (R : ℝ) ^ 2)
  rw [← mul_assoc, mul_comm (64 * (R : ℝ) ^ 2) (l ^ 2), hlR, one_mul] at h9
  refine h9.trans_eq ?_
  simp only [expense, Function.Embedding.coeFn_mk, Sum.elim_inl, single]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
