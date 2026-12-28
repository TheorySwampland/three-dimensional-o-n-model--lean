module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Reflection

/-!
# Bounded single-bond mirrors from separated longitudinal blocks

At a radius attaining the running maximum, the half-radius mirror is at most
nine times the current one. Choosing a fixed small ratio of block radius to
mirror radius makes the two errors small enough for polarization. The mass
bound converts the resulting lower bound into a contradiction with `Small`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

namespace Approximation

open Construction.Displacement
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R s k n : ℕ} {i : Fin 3}

/-- The same integer ratio controls the displacement error and the test constants. -/
theorem scales (hn : 20000 * rate ≤ (n:ℝ)) (hR : n ≤ R) :
    ∃ s : ℕ, 0 < s ∧ 1040*s ≤ R ∧ R ≤ (2*n)*s ∧
      3 * rate * (130*s : ℕ) / R ≤ 1/36 := by
  have hn' : 20000 ≤ n := by
    have : (20000:ℝ) ≤ n := by linarith only [hn, rate_one]
    exact_mod_cast this
  have hp : 0 < n := by omega
  let s := R/n
  have hs : 0 < s := Nat.div_pos hR hp
  have hlo : n*s ≤ R := Nat.mul_div_le R n
  refine ⟨s, hs, (Nat.mul_le_mul_right _ (by omega : 1040 ≤ n)).trans hlo, ?_, ?_⟩
  · have hu : R < n*(s+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hm := Nat.mod_add_div R n
      have := Nat.mod_lt R hp
      dsimp [s]
      omega
    rw [mul_assoc, mul_left_comm 2 n s]
    exact hu.le.trans (Nat.mul_le_mul_left n (by omega))
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hr]
  have hns : 20000 * rate * (s:ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg s)).trans (by exact_mod_cast hlo)
  push_cast
  linarith only [hns, mul_nonneg rate_pos.le (Nat.cast_nonneg s)]

theorem half_bound (h : Flow.Record ν R ((R:ℝ)^2 * mirror ν (Flow.atom i) R))
    (hR : 2 ≤ R) :
    mirror ν (Flow.atom i) (R/2) ≤ 9 * mirror ν (Flow.atom i) R := by
  have hp : 0 < ((R/2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (R:ℝ) ≤ 3 * ((R/2:ℕ):ℝ) := by exact_mod_cast (show R ≤ 3*(R/2) by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  refine (h.2 (R/2) (by omega) i).trans ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2)
    (mirror_nonneg ν (Flow.atom i) R)).trans_eq (by ring)

theorem near (hν : IsFreeBoundaryState betaChi ν)
    (h : Flow.Record ν R ((R:ℝ)^2 * mirror ν (Flow.atom i) R))
    (hs : 0 < s) (hR : 1040*s ≤ R) (he : 3 * rate * (130*s : ℕ) / R ≤ 1/36)
    {u : Site} (hu : u ∈ box (128*s)) :
    mirror ν (lump s i u - mass s • Flow.atom i) R ≤
      mirror ν (mass s • Flow.atom i) R / 4 := by
  rw [Shell.mirror_smul, abs_of_pos (mass_pos hs)]
  refine (lump_error hν i hs hR hu).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul he (half_bound h (by omega)) (mirror_nonneg ..) (by norm_num))
    (mass_pos hs).le).trans_eq (by ring)

def tolerance (k : ℕ) : ℝ := 1 / (16 * (k:ℝ)^6)

theorem tolerance_pos (hk : 0 < k) : 0 < tolerance k := by unfold tolerance; positivity

theorem strict_gap (hs : 0 < s) (hk : 0 < k) (hr : R ≤ k*s)
    {m : ℝ} (hm : 1 ≤ (R:ℝ)^2 * m) :
    (R:ℝ)^2 * (tolerance k * ((R:ℝ)^2 * m)^2) < (mass s * m)^2 / 8 := by
  have hm' : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le hm) (sq_nonneg _)
  have hkr : (R:ℝ)^3 ≤ (k:ℝ)^3 * mass s := by
    have hle : (R:ℝ) ≤ k*(s:ℝ) := by exact_mod_cast hr
    have h := pow_le_pow_left₀ (Nat.cast_nonneg R) hle 3
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mass_bound hs) (by positivity))
  calc
    _ = ((R:ℝ)^3 * m)^2 / (16 * (k:ℝ)^6) := by unfold tolerance; ring
    _ ≤ ((k:ℝ)^3 * mass s * m)^2 / (16 * (k:ℝ)^6) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hkr hm'.le) 2)
        (by positivity)
    _ = (mass s * m)^2 / 16 := by
      have hkp : 0 < (k:ℝ) := by positivity
      field_simp
    _ < _ := by
      have := mass_pos hs
      exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num)

def peak (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (i : Fin 3) : ℝ :=
  (R:ℝ)^2 * mirror ν (Flow.atom i) R

theorem eventual_ceiling (h : Small ν) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ N : ℕ, ∃ A₀ : ℝ, ∀ R : ℕ, N ≤ R → ∀ i : Fin 3, Flow.Record ν R (peak ν R i) →
      peak ν R i < A₀ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (20000 * rate)
  have hn' : 0 < n := Nat.cast_pos.mp ((mul_pos (by norm_num) rate_pos).trans hn)
  have hk : 0 < 2*n := by omega
  obtain ⟨N,A₀,hf⟩ := h (2*n) (2*n:ℕ) (tolerance (2*n))
    (Nat.cast_pos.mpr hk) (tolerance_pos hk)
  refine ⟨max N n, A₀, ?_⟩
  intro R hR i hi
  by_contra! hA
  obtain ⟨s,hs,hr,hk',he⟩ := scales hn.le (by omega : n ≤ R)
  have hu := origin_mem (3*R)
  have hv := center_mem i (by omega : 128*s ≤ R)
  have hb := hf R (by omega) _ hA hi s hk' (by omega) _ _ hu hv
    (center_separated i (by omega)) _ _
    (tent_smooth hs (by omega) hk' hu) (tent_smooth hs (by omega) hk' hv)
    (fun _ hx => tent_zero hx) (fun _ hx => tent_zero hx)
  have hx : InBox ν R (mass s • Flow.atom i) :=
    ((atom_box ν i).enlarge (by omega : 1 ≤ R)).smul _
  have hl := mixed_lower hν hx
    (lump_box hν i hs hr (origin_mem (128*s))) (lump_box hν i hs hr (offset_mem s i))
    (near hν hi hs hr he (origin_mem (128*s))) (near hν hi hs hr he (offset_mem s i))
  have hm := hl.trans (le_abs_self _)
  rw [Shell.mirror_smul, abs_of_pos (mass_pos hs), mixed_eq hν i hs hr] at hm
  exact (strict_gap hs hk hk' hi.1).not_ge
    (hm.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))

/-- Bound every finite record by taking an actual maximizing scale and direction. -/
theorem bounded_of_ceiling {N : ℕ} {A₀ : ℝ}
    (h : ∀ R : ℕ, N ≤ R → ∀ i : Fin 3, Flow.Record ν R (peak ν R i) →
      peak ν R i < A₀) : Flow.BoundedMirror ν := by
  let sample (r : ℕ) (p : Fin (r+1) × Fin 3) := peak ν p.1.val p.2
  obtain ⟨B,hB⟩ := (Set.finite_range (sample N)).bddAbove
  let A := max 1 (max A₀ B)
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨A, fun R => ⟨ha, ?_⟩⟩
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (sample R) Finset.univ_nonempty
  have hu (s : ℕ) (hs : s ≤ R) (i : Fin 3) : peak ν s i ≤ peak ν p.1.val p.2 :=
    hp (⟨s,by omega⟩,i) (Finset.mem_univ _)
  intro s hs i
  refine (hu s hs i).trans ?_
  by_contra! ht
  have hr : Flow.Record ν p.1.val (peak ν p.1.val p.2) :=
    ⟨ha.trans ht.le, fun r hr => hu r (by omega)⟩
  by_cases hN : N ≤ p.1.val
  · exact (h _ hN _ hr).not_ge ((le_max_left A₀ B).trans ((le_max_right _ _).trans ht.le))
  have hl : peak ν p.1.val p.2 ≤ B :=
    hB ⟨(⟨p.1.val,by omega⟩,p.2),rfl⟩
  exact ht.not_ge (hl.trans ((le_max_right _ _).trans (le_max_right _ _)))

end Approximation

/-- Separated block smallness prevents an unbounded sequence of mirror records. -/
theorem Small.boundedMirror {ν : ProbabilityMeasure (SpinConfiguration 2)} (h : Small ν)
    (hν : IsFreeBoundaryState betaChi ν) : Flow.BoundedMirror ν := by
  obtain ⟨_,_,h'⟩ := Approximation.eventual_ceiling h hν
  exact Approximation.bounded_of_ceiling h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
