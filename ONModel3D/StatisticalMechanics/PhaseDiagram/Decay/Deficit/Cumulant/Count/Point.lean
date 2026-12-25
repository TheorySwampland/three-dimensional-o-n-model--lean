module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Block

/-! The pointwise bound for the square of a joint cumulant of the amplitudes at a record, by the
exponential of a fixed fraction of the rank integral, corollary C of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Table.Layer Table.Position Table.Rank Model

/-- A direction as the height of a lattice direction. -/
theorem exists_face (a : Fin 9) : ∃ n, IsFace n ∧ ∀ y z : Site,
    |∑ c, integer a c * (y c - z c)| ≤ |n.ht y - n.ht z| := by
  have ax (k : Fin 3) (y z : Site) (h : ∑ c, integer a c * (y c - z c) = y k - z k) :
      |∑ c, integer a c * (y c - z c)| ≤ |(Normal.axis k).ht y - (Normal.axis k).ht z| := by
    rw [h]
    change _ ≤ |2 * y k - 2 * z k|
    rw [← mul_sub, abs_mul, abs_two]
    linarith [abs_nonneg (y k - z k)]
  have dg (k i : Fin 3) (hk : k ≠ i) (s : ℤ) (hs : s = 1 ∨ s = -1) (y z : Site)
      (h : ∑ c, integer a c * (y c - z c) = (y k + s * y i) - (z k + s * z i)) :
      |∑ c, integer a c * (y c - z c)| ≤
        |(Normal.diag k i hk s hs).ht y - (Normal.diag k i hk s hs).ht z| := by
    rw [h]; exact le_rfl
  fin_cases a
  · exact ⟨.axis 0, .inl ⟨0, rfl⟩, fun y z => ax 0 y z (by simp [Fin.sum_univ_three, integer])⟩
  · exact ⟨.axis 1, .inl ⟨1, rfl⟩, fun y z => ax 1 y z (by simp [Fin.sum_univ_three, integer])⟩
  · exact ⟨.axis 2, .inl ⟨2, rfl⟩, fun y z => ax 2 y z (by simp [Fin.sum_univ_three, integer])⟩
  · exact ⟨.diag 0 1 (by decide) 1 (.inl rfl), .inr ⟨0, 1, _, 1, _, rfl⟩, fun y z =>
      dg 0 1 _ 1 _ y z (by simp [Fin.sum_univ_three, integer]; ring)⟩
  · exact ⟨.diag 0 1 (by decide) (-1) (.inr rfl), .inr ⟨0, 1, _, -1, _, rfl⟩, fun y z =>
      dg 0 1 _ (-1) _ y z (by simp [Fin.sum_univ_three, integer]; ring)⟩
  · exact ⟨.diag 0 2 (by decide) 1 (.inl rfl), .inr ⟨0, 2, _, 1, _, rfl⟩, fun y z =>
      dg 0 2 _ 1 _ y z (by simp [Fin.sum_univ_three, integer]; ring)⟩
  · exact ⟨.diag 0 2 (by decide) (-1) (.inr rfl), .inr ⟨0, 2, _, -1, _, rfl⟩, fun y z =>
      dg 0 2 _ (-1) _ y z (by simp [Fin.sum_univ_three, integer]; ring)⟩
  · exact ⟨.diag 1 2 (by decide) 1 (.inl rfl), .inr ⟨1, 2, _, 1, _, rfl⟩, fun y z =>
      dg 1 2 _ 1 _ y z (by simp [Fin.sum_univ_three, integer]; ring)⟩
  · exact ⟨.diag 1 2 (by decide) (-1) (.inr rfl), .inr ⟨1, 2, _, -1, _, rfl⟩, fun y z =>
      dg 1 2 _ (-1) _ y z (by simp [Fin.sum_univ_three, integer]; ring)⟩

/-- A label which is not separated is blocked in all nine directions. -/
theorem blocked {ι : Type} {x : ι → Site} {E : Set Site} {g : ℝ} {C : Finset (Option ι)} {i : ι}
    (hC : none ∉ C) (h : ¬ Apart x E g C i) (a : Fin 9) : ∃ k, k ≠ i ∧ some k ∈ C ∧
      |pair a (point (position x) i - point (position x) k)| ≤ g := by
  obtain ⟨n, hn, hle⟩ := exists_face a
  by_contra hk
  push Not at hk
  refine h ⟨n, hn, fun k hki hkC => ?_, fun h => absurd h hC⟩
  refine (hk k hki hkC).le.trans ?_
  have e : pair a (point (position x) i - point (position x) k) =
      ((∑ c, integer a c * (x i c - x k c) : ℤ) : ℝ) := by
    simp [pair, direction, point, position]
  rw [e, ← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast hle (x i) (x k)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The joint cumulant of the amplitudes at the positions `x`. -/
def kernel (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) {ι : Type} [Fintype ι]
    [DecidableEq ι] (x : ι → Site) : ℝ :=
  Tensor.joint (state ν.toMeasure) (amp i j) x

theorem kernel_eq {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : ι → Site) :
    kernel i j ν x = ∏ B ∈ {(univ : Finset ι).map .some},
      cum ν.toMeasure (fun k => k.elim (fun _ => 0) fun k => amp i j (x k)) B := by
  rw [prod_singleton]
  have h := Table.Partition.cumulant_map (state ν.toMeasure) (.some : ι ↪ Option ι)
    (fun k : Option ι => k.elim (fun _ => 0) fun k => amp i j (x k)) (univ_nonempty (α := ι))
  rw [kernel, Tensor.joint]
  exact h.symm

/-- Corollary C, with `n` at least the number of the labels. -/
theorem kernel_point (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R → ∀ L : ℝ,
      1 ≤ L → L ≤ R → ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
        Fintype.card ι ≤ n → ∀ (x : ι → Site) (mask : Fin 2 → ι → Prop) (τ : Fin 2 → ℝ)
          (T : Finset ι) (Λ : ℝ), 1 ≤ Λ → (∀ k ∉ T, mask 0 k) →
            (∀ k ∉ T, τ 0 < x k 0 ∧ (x k 0 : ℝ) ≤ τ 0 + Λ) →
              ((n:ℝ) ^ 20 ≤ L → ∃ k l c, L < |(x k c : ℝ) - x l c|) →
                kernel i j ν x ^ 2 ≤ (n:ℝ) ^ (3000 * Fintype.card ι) *
                  (double i j ν R * (R / L) ^ ρ) ^ (2 * Fintype.card ι) *
                    min 1 (Λ / L) ^ thin ι T *
                      Real.exp ((1 - 1/10^4) * energy (rows mask) (offset mask τ) L (position x)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := merge_record h (ε := 1/10^6) (by norm_num) (by norm_num) hρ0 (by linarith) C₀
  refine ⟨max n₀ 15, by omega, fun n hn R hR hrec L hL hLR ι _ _ h2 hdn x mask τ T Λ hΛ hT hτ hw => ?_⟩
  set d := Fintype.card ι with hd
  have hn15 : (15:ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ 15).trans hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  set M : ℝ := ((n ^ 20 : ℕ) : ℝ) with hM
  have hMn : M = (n:ℝ) ^ 20 := by rw [hM]; push_cast; rfl
  have hMge : (n:ℝ) ≤ M := by rw [hMn]; exact le_self_pow₀ hn1 (by norm_num)
  have hM15 : 15 ≤ M := hn15.trans hMge
  have hM1 : 1 < M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨J, hJ, hJL, hLJ, hJ0⟩ := exists_last (ε := 1/10^6) hM1 (by norm_num) le_rfl hL
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let D : Finset (Finset (Option ι)) := {(univ : Finset ι).map .some}
  have hcard : #((univ : Finset ι).map (.some : ι ↪ Option ι)) = d := by rw [card_map, card_univ]
  have hD : Family D := ⟨by simp [D], fun C hC => by
    rw [mem_singleton.1 hC, hcard]; exact h2⟩
  have hall (k : ι) : some k ∈ (univ : Finset ι).map .some := mem_map.2 ⟨k, mem_univ k, rfl⟩
  set e := energy (rows mask) (offset mask τ) L (position x)
  set q := Real.log M * (thin ι T * #{j ∈ Icc 1 J | Λ ≤ M ^ j})
  set Z₀ := Real.exp (((1 - 1/10^4) * e + 100 * d * Real.log M - q) / 2)
  have hmain := hn₀ n ((le_max_left _ _).trans hn) R hR hrec L J d hLR (by rwa [hMn] at hJL)
    (by omega) hdn ι x ∅ (fun _ => 0) (.const 0) (by simp) measurable_const D hD
    (fun k => ⟨_, mem_singleton_self _, hall k⟩) (by rw [sum_singleton, hcard]) Z₀ fun t s hs => by
      have hB := cost_energy (K := ⟨x, fun _ _ => True, fun l => M ^ l,
        fun l => Apart x ∅ (gap M L (1/10^6) l)⟩) (mask := mask) (τ := τ) (Λ := Λ) hM15 ((Nat.cast_le.2 hdn).trans hMge)
        hρ0 hρ (by norm_num) le_rfl hL hJ T hT hτ (fun _ _ => trivial) (fun _ => rfl)
        (fun l C i hC hf a => blocked hC hf a) hD
        (fun C hC => by rw [mem_singleton.1 hC]; simp)
        (fun k => ⟨_, mem_singleton_self _, hall k⟩)
        (fun h1 C hC => by
          have hML : (n:ℝ) ^ 20 ≤ L := by
            rw [← hMn]
            by_contra hn
            have := hJ0 (not_le.1 hn)
            omega
          obtain ⟨k, l, c, hkl⟩ := hw hML
          rw [mem_singleton.1 hC]
          exact ⟨k, l, c, hall k, hall l, hJL.trans_lt hkl⟩) hs
      have hpos : 0 < cost M L ρ (1/10^6) J t s := by
        have hL0 : 0 < L := by linarith
        unfold cost; positivity
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 ?_
      change 2 * Real.log (cost M L ρ (1/10^6) J t s) + q ≤ (1 - 1/10^4) * e + _ at hB
      linarith
  rw [← kernel_eq] at hmain
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  have hL0 : 0 < L := by linarith
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  set b := double i j ν R * (R / L) ^ ρ
  have hb0 : 0 < b := by positivity
  have hz : (L / ((n:ℝ) ^ 20) ^ J) ^ (ρ * d) ≤ (n:ℝ) ^ (300 * d) := by
    rw [← hMn]
    have h1 : 1 ≤ L / M ^ J := (one_le_div (by positivity)).2 hJL
    have h2 : L / M ^ J ≤ M ^ 13 := (div_le_iff₀ (by positivity)).2 hLJ
    calc (L / M ^ J) ^ (ρ * d) ≤ (M ^ 13) ^ (ρ * d) := Real.rpow_le_rpow (by linarith) h2 (by positivity)
      _ ≤ (M ^ 13) ^ ((15 / 13 : ℝ) * d) := by
          refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hM1.le) ?_
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (n:ℝ) ^ (300 * d) := by
          rw [hMn, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le]
          congr 1; push_cast; ring
  have hkey : |kernel i j ν x| ≤ (n:ℝ) ^ (348 * d) * b ^ d * Z₀ := by
    refine hmain.trans ?_
    calc _ ≤ (n:ℝ) ^ (48 * d) * b ^ d * (n:ℝ) ^ (300 * d) * Z₀ := by gcongr
      _ = _ := by rw [show 348 * d = 48 * d + 300 * d by ring, pow_add]; ring
  have hZ : Z₀ ^ 2 = Real.exp ((1 - 1/10^4) * e) * M ^ (100 * d) * Real.exp (-q) := by
    have e1 : M ^ (100 * d) = Real.exp (100 * d * Real.log M) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hM0]
      push_cast; ring_nf
    rw [e1, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have hth0 : 0 ≤ thin ι T := thin_nonneg T
  have hth1 : thin ι T ≤ d := thin_le T
  have hq := thick_count (θ := thin ι T) hM1 hL hLJ hΛ hth0
  have hq2 : (M ^ 13) ^ thin ι T ≤ (n:ℝ) ^ (260 * d) := by
    calc (M ^ 13) ^ thin ι T ≤ (M ^ 13) ^ (d:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hM1.le) hth1
      _ = _ := by
          rw [hMn, Real.rpow_natCast, ← pow_mul, ← pow_mul]
          congr 1; ring
  have hmin : 0 ≤ min 1 (Λ / L) ^ thin ι T := Real.rpow_nonneg (by positivity) _
  rw [← sq_abs]
  calc |kernel i j ν x| ^ 2 ≤ ((n:ℝ) ^ (348 * d) * b ^ d * Z₀) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hkey 2
    _ = (n:ℝ) ^ (696 * d) * b ^ (2 * d) * (Real.exp ((1 - 1/10^4) * e) * M ^ (100 * d) *
          Real.exp (-q)) := by rw [mul_pow, mul_pow, hZ, ← pow_mul, ← pow_mul]; ring
    _ ≤ (n:ℝ) ^ (696 * d) * b ^ (2 * d) * (Real.exp ((1 - 1/10^4) * e) * M ^ (100 * d) *
          ((n:ℝ) ^ (260 * d) * min 1 (Λ / L) ^ thin ι T)) := by
        gcongr
        exact hq.trans (mul_le_mul_of_nonneg_right hq2 hmin)
    _ = (n:ℝ) ^ (2956 * d) * (b ^ (2 * d) * min 1 (Λ / L) ^ thin ι T *
          Real.exp ((1 - 1/10^4) * e)) := by
        rw [hMn, ← pow_mul, show 2956 * d = 696 * d + 20 * (100 * d) + 260 * d by ring, pow_add,
          pow_add]; ring
    _ ≤ (n:ℝ) ^ (3000 * d) * (b ^ (2 * d) * min 1 (Λ / L) ^ thin ι T *
          Real.exp ((1 - 1/10^4) * e)) := by
        gcongr
        norm_num
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
