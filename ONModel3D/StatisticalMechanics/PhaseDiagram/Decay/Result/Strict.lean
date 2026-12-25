module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Wick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Result

/-! The strict power for three and four components from the fourth-order
deficit at the fast records, non-gaussianity/summable/strict.md. The state is
any boundary state. The loss is measured in the units of the field limit,
which differ from the box deficit by a bounded amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Result

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility susceptibility_pos susceptibility_mono
  spinTwoPoint_decay pointDecayConstant pointDecayConstant_pos)
open QuantumFieldTheory.SpinField.NonGaussian.Budget (dyadicLog)
open Merge (level Fast Wide)
open Flat (loss boundary_input)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- A dyadic record of any exponent is comparable with all smaller radii. -/
theorem record_level (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {κ : ℝ}
    (hκ : 0 ≤ κ) {n : ℕ} (hr : ∀ l ≤ n, level κ (fun n => double i j ν (2^n)) l ≤
      level κ (fun n => double i j ν (2^n)) n) :
    IsRecord (double i j ν) κ ((2:ℝ)^κ) (2^n) :=
  Current.wide_nonneg (fun _ _ _ hm => Current.double_antitone h hij hm)
    (fun _ => Real.sqrt_nonneg _) hκ ((Current.record_log hN h hij κ n).mpr hr)

/-- Growth of the second charge at a flat wide record. -/
theorem grow (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {η : ℝ} (hη : 0 < η) : ∃ k : ℕ, 1 ≤ k ∧ ∃ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      loss (fun x => (h.point x).1) (n+1) - loss (fun x => (h.point x).1) n < δ →
        Wide (fun n => double i j ν (2^n)) n →
          level (1+η) (fun n => double i j ν (2^n)) n + η*k/2 ≤
            level (1+η) (fun n => double i j ν (2^n)) (n+k) := by
  have h52 : (0:ℝ) ≤ 5/2 := by norm_num
  obtain ⟨c,hc,hg⟩ := Tensor.double_of_flat h hij
    (Growth.tensor_separated h hij h52 ((2:ℝ)^(5/2:ℝ)))
    (Growth.tensor_average h hij h52 (by norm_num) ((2:ℝ)^(5/2:ℝ))) h52
  obtain ⟨k,hk⟩ := exists_nat_ge (max 1 (2 * |Real.logb 2 c| / η))
  have hk1 : (1:ℝ) ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 * |Real.logb 2 c| / η ≤ k := (le_max_right _ _).trans hk
  rw [div_le_iff₀ hη] at hk2
  refine ⟨k,by exact_mod_cast hk1,Flat.of_flat hN h fun m hm hf => ?_⟩
  by_cases hw : ∀ n, Wide (fun n => double i j ν (2^n)) (m n)
  · obtain ⟨n,hn⟩ := (hg k m hm (fun n => record_level hN h hij h52 (hw n))
      (Flat.newtonian_of_flat hN h hm hf) (Flat.wick_of_flat hN h hij hm hf)).exists
    refine ⟨n,fun _ => ?_⟩
    have hb (n : ℕ) := Current.double_pos hN h hij (2^n)
    have h2 : (0:ℝ) < 2^(-(k:ℝ)) := Real.rpow_pos_of_pos two_pos _
    have h3 := Real.logb_le_logb_of_le one_lt_two (mul_pos (mul_pos hc h2) (hb (m n))) hn
    rw [Real.logb_mul (mul_pos hc h2).ne' (hb _).ne', Real.logb_mul hc.ne' h2.ne',
      Real.logb_rpow two_pos (by norm_num)] at h3
    have h4 := neg_abs_le (Real.logb 2 c)
    unfold level
    push_cast
    linarith
  · push Not at hw
    obtain ⟨n,hn⟩ := hw
    exact ⟨n,fun h' => absurd h' hn⟩

/-- The jump of the second charge in the units of the field limit. -/
theorem jump (hN : 2 ≤ N.val) (hN4 : N.val ≤ 4) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ δ > 0, ∃ c > 0, ∃ n₀ : ℕ, ∀ r ≥ n₀, ∀ s ≥ r, Wide (fun n => double i j ν (2^n)) r →
      loss (fun x => (h.point x).1) (s+1) - loss (fun x => (h.point x).1) s < δ →
        c * (4:ℝ)^(-((s:ℝ) - r + loss (fun x => (h.point x).1) s -
          loss (fun x => (h.point x).1) r)) * double i j ν (2^r) ≤ double i j ν (2^s) := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  obtain ⟨C,hC⟩ := Flat.loss_close hi h₀ hX
  obtain ⟨δ,hδ,c,hc,n₁,hd⟩ := Product.double_of_wide h hN4 hij
    (Growth.tensor_average h hij (by norm_num) (by norm_num) _)
  obtain ⟨δ',hδ',n₂,hs⟩ := Flat.deficit_step hN h hδ
  refine ⟨δ',hδ',c * (4:ℝ)^(-(2*C)),by positivity,max n₁ n₂,fun r hr s hrs hw hl => ?_⟩
  refine le_trans ?_ (hd r ((le_max_left _ _).trans hr) s hrs hw
    (hs s (((le_max_right _ _).trans hr).trans hrs) hl))
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [mul_assoc, ← Real.rpow_add (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hc.le
  have h1 := (abs_le.mp (hC s)).1
  have h2 := (abs_le.mp (hC r)).2
  change _ ≤ -((s:ℝ) - r + (2*(s:ℝ) - dyadicLog (susceptibility ν) s) -
    (2*(r:ℝ) - dyadicLog (susceptibility ν) r))
  linarith

/-- A power gain on the dyadic scales is a power gain at all radii. -/
theorem power_of_loss (h : Threshold.BoundaryState β ν)
    (hi : QuantumFieldTheory.SpinField.NonGaussian.Mesh.Input ν) {ε C : ℝ} (hε : 0 < ε)
    (hl : ∀ n : ℕ, ε * n - C ≤ 2 * n - dyadicLog (susceptibility ν) n) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ R : ℕ, 0 < R → susceptibility ν R ≤ C * (R:ℝ)^(2-ε) ∧
      ∀ a : Fin 3, spinTwoPoint ν (Pi.single a (R:ℤ)) ≤ C * (R:ℝ)^(-1-ε) := by
  have hg : ∀ x, 0 ≤ spinTwoPoint ν x := fun x => (h.point x).1
  have hp := pointDecayConstant_pos
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hdy (n : ℕ) : susceptibility ν (2^n) ≤ (2:ℝ)^C * ((2:ℝ)^n)^(2-e) := by
    have hX := susceptibility_pos hg (2^n)
    have h1 := hl n
    have h2 : e * n ≤ ε * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
      ← Real.logb_le_iff_le_rpow one_lt_two hX]
    unfold dyadicLog at h1
    linarith
  let K := (2:ℝ)^C * 2^(2-e)
  have hK : 0 < K := by positivity
  have hX (R : ℕ) (hR : 0 < R) : susceptibility ν R ≤ K * (R:ℝ)^(2-e) := by
    have h1 := Nat.lt_pow_succ_log_self one_lt_two R
    have h2 := Nat.pow_log_le_self 2 hR.ne'
    refine ((susceptibility_mono hg h1.le).trans (hdy _)).trans ?_
    have h3 : ((2:ℝ)^(Nat.log 2 R + 1)) ≤ 2 * R := by
      rw [pow_succ']
      have : ((2:ℝ)^(Nat.log 2 R)) ≤ R := by exact_mod_cast h2
      linarith
    calc (2:ℝ)^C * ((2:ℝ)^(Nat.log 2 R).succ)^(2-e) ≤ 2^C * (2 * (R:ℝ))^(2-e) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h3 (by linarith))
            (by positivity)
      _ = _ := by
          rw [Real.mul_rpow two_pos.le (Nat.cast_nonneg _)]
          simp only [K]
          ring
  refine ⟨e,he,max K (pointDecayConstant * K),by positivity,fun R hR => ?_⟩
  have hR0 : (0:ℝ) < R := Nat.cast_pos.mpr hR
  refine ⟨(hX R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun a => ?_⟩
  have hd : (R:ℝ) ≤ dist (Pi.single a (R:ℤ) : Site) 0 := by
    have := dist_le_pi_dist (Pi.single a (R:ℤ) : Site) 0 a
    simpa [Int.dist_eq] using this
  refine (spinTwoPoint_decay hi.reflected hi.symmetric hg hR hd).trans ?_
  calc pointDecayConstant * susceptibility ν R / (R:ℝ)^3
      ≤ pointDecayConstant * (K * (R:ℝ)^(2-e)) / (R:ℝ)^3 := by gcongr; exact hX R hR
    _ = pointDecayConstant * K * (R:ℝ)^(-1-e) := by
        rw [show -1-e = (2-e) - (3:ℕ) by push_cast; ring,
          Real.rpow_sub hR0 (2-e) (3:ℕ), Real.rpow_natCast]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The strict power for at most four components, with the fourth-order
deficit at the fast records as the only premise. -/
theorem strict_of_deficit (hN : 2 ≤ N.val) (hN4 : N.val ≤ 4) (h : Threshold.BoundaryState β ν)
    (hij : i ≠ j) (hd : Deficit.HasDeficit i j ν) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ R : ℕ, 0 < R → susceptibility ν R ≤ C * (R:ℝ)^(2-ε) ∧
      ∀ a : Fin 3, spinTwoPoint ν (Pi.single a (R:ℤ)) ≤ C * (R:ℝ)^(-1-ε) := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  obtain ⟨η,hη,hη',φ,hφ,hd⟩ := hd
  obtain ⟨c₀,hc₀,hd⟩ := hd ((2:ℝ)^(1+η))
  obtain ⟨δ₁,hδ₁,n₁,h1⟩ := Deficit.loss_of_deficit hN h hφ hc₀ hd
  obtain ⟨k,hk,δ₂,hδ₂,n₂,h2⟩ := grow hN h hij hη
  obtain ⟨δ₃,hδ₃,c,hc,n₃,h3⟩ := jump hN hN4 h hij
  obtain ⟨C₀,hC₀⟩ := Flat.loss_close hi h₀ hX
  have hm : Antitone fun n => double i j ν (2^n) := fun m n hmn =>
    Current.double_antitone h hij (Nat.pow_le_pow_right two_pos hmn)
  let δ := min δ₁ (min δ₂ δ₃)
  have e1 : δ ≤ δ₁ := min_le_left _ _
  have e2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε,hε,C,hC⟩ := Merge.loss_linear (b := fun n => double i j ν (2^n))
    (D := loss fun x => (h.point x).1) (η := η) (δ := δ) (k := k)
    (j₀ := max n₁ (max n₂ n₃)) (fun n => Current.double_pos hN h hij _) hm (by positivity) hη hη' hk
    (fun ε hε => Flat.drift hi h₀ hX hε) ⟨2 + 2*C₀,fun n => by
      have a1 := (abs_le.mp (hC₀ (n+1))).2
      have a2 := (abs_le.mp (hC₀ n)).1
      have a3 : dyadicLog (susceptibility ν) n ≤ dyadicLog (susceptibility ν) (n+1) :=
        Real.logb_le_logb_of_le one_lt_two (susceptibility_pos hi.positive.twoPoint_nonneg _)
          (susceptibility_mono hi.positive.twoPoint_nonneg (Nat.pow_le_pow_right two_pos n.le_succ))
      push_cast at a1
      linarith⟩
    (fun n hn hf => e1.trans (h1 n ((le_max_left _ _).trans hn)
      (record_level hN h hij (by linarith) hf)))
    (fun n hn hw hl => h2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
      (hl.trans_le e2) hw)
    ⟨c,hc,fun r hr s hs hw hl => h3 r (((le_max_right _ _).trans (le_max_right _ _)).trans hr) s hs hw
      (hl.trans_le e3)⟩
    (fun n => by
      obtain ⟨m,hmn,hr⟩ := Current.exists_record hN h hij (ρ := 5/2) (by norm_num) n
      exact ⟨m,hmn,(Current.record_log hN h hij (5/2) m).mp hr⟩)
  refine power_of_loss h hi hε (C := C + C₀) fun n => ?_
  have := (abs_le.mp (hC₀ n)).2
  linarith [hC n]

/-- The statement at the periodic susceptibility threshold. -/
theorem strict_at_star (hN : 2 ≤ N.val) (hN4 : N.val ≤ 4) (hij : i ≠ j)
    (hd : Deficit.HasDeficit i j (isotropicState N (Threshold.betaStar N))) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ R : ℕ, 0 < R →
      susceptibility (isotropicState N (Threshold.betaStar N)) R ≤ C * (R:ℝ)^(2-ε) ∧
      ∀ a : Fin 3, spinTwoPoint (isotropicState N (Threshold.betaStar N)) (Pi.single a (R:ℤ)) ≤
        C * (R:ℝ)^(-1-ε) :=
  strict_of_deficit hN hN4 (Threshold.state_at_star hN) hij hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Result
end
