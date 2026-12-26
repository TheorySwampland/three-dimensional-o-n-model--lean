module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Translate

/-! High frequencies of the unconditioned cumulants, slow/fine.md (2).
The operator can have any nonempty set of labels on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {r k : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b : ℝ}

open MeasureTheory Table.Partition

theorem rate_eq {ι : Type} (I : Finset ι) {R : ℝ} (hR : 0 ≤ R) (a : ι → ℕ) (θ : ℝ) :
    rate I R a θ = ∏ i ∈ I, ((a i:ℝ)/R)^θ := by
  refine prod_congr rfl fun i _ => ?_
  rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]

theorem charge_row {C : ℝ} {n : ℕ} (hn : (n:ℝ) ≤ C) (hc : 1 + 27 * max 1 b ≤ C)
    (hr : 1 ≤ r) :
    (1+27*max 1 b)^r * ((↑(n*r:ℕ):ℝ)^(3165*r)) ≤ (C*r)^((3166:ℝ)*r) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hc' : 0 ≤ C := (Nat.cast_nonneg _).trans hn
  rw [show (3166:ℝ)*r = ((r + 3165*r:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_add]
  push_cast
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (hc.trans (le_mul_of_one_le_right hc' hr')) _)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hn (by positivity)) _)
    (by positivity) (by positivity)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The full-box cumulant bound with gain per high row. Killing constants suffices. -/
theorem zero (h : Setting β ν i j) : FineZero i j ν := by
  refine ⟨1/32000000, by norm_num, 3166, 1, 1/10000, by norm_num, fun η hη hη' C₀ b k hk => ?_⟩
  have hρ : 1+η ≤ 1.0001 := by linarith
  obtain ⟨n₀,_,hp⟩ := signal_point h (by linarith : 1 ≤ 1+η) hρ C₀
  obtain ⟨n₁,hc⟩ := exists_budget (by norm_num : (1:ℝ) ≤ 32)
  let n := max 26 (max n₀ n₁)
  let C := max (n:ℝ) (1 + 27 * max 1 b)
  have hC : 1 ≤ C := by unfold C; linarith [le_max_right (n:ℝ) (1+27*max 1 b),le_max_left 1 b]
  refine ⟨C,hC,1,fun R hR hrec o p r hr D d H hs he s _ hu hv => ?_⟩
  have hr' : 1 ≤ r := by omega
  have hn : n ≤ n*r := Nat.le_mul_of_pos_right _ hr'
  have hm : 26*r ≤ n*r := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hb := hc (n*r) (by apply le_trans _ hn; unfold n; omega)
  have hl := hp (n*r) (by apply le_trans _ hn; unfold n; omega) R hR hrec
  have hst : Stencil o D d k b H := ⟨hk,fun a ha => (hs a ha).1,he⟩
  have hA := rate_nonneg (D := D) (d := d) (θ := 1/32000000) (Nat.cast_nonneg (α := ℝ) R)
  let A := (↑(n*r:ℕ):ℝ)^(3165*r) * rate D R d (1/32000000)
  have h₁ (z) (hz : z ∈ choices d) : Bound (table s (front₀ p 0 R R) fun x =>
      |mixed D (Tensor.joint (state ν.toMeasure) (signalAt i j ν R)) x z|) A := by
    have hdata : Data (n*r) R (double i j ν R) (1+η) D d z
        (Tensor.joint (state ν.toMeasure) (signalAt i j ν R)) :=
      ⟨hb,by simpa using hr,by rw [Fintype.card_fin]; omega,hR,
        (Growth.profile h.state h.ne).double_pos R,hρ,fun a ha => ⟨hst.side a,(hs a ha).2⟩,
        fun a _ => choices_step hz a,fun L hL hLR => by
          rw [Fintype.card_fin]; exact hl L hL hLR r hr hm⟩
    simpa only [A,Fintype.card_fin] using hdata.absolute p s hu hv
  refine (hst.estimate p s (by unfold A; positivity) h₁).mono ?_
  rw [← rate_eq D (Nat.cast_nonneg R)]
  unfold A
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (charge_row (le_max_left _ _) (le_max_right _ _) hr') hA

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
