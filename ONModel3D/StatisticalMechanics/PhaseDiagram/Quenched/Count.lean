module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Marks
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Counts of independent marks in continuity/quenched.md, lines 82–88.
The centered second moment retains only the diagonal terms. This gives
an absolute error estimate even for a reading depending on every mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open scoped Classical

variable {T : Type} [Fintype T]

def count (A : Finset T) (j : Fin 3) (ω : T → Option (Fin 3)) : ℝ :=
  ∑ a ∈ A, if ω a = some j then 1 else 0

private def hit (j : Fin 3) (t : Option (Fin 3)) : ℝ := if t = some j then 1 else 0

private theorem sum_chance_hit (s : ℝ) (c : Fin 3 → ℝ) (j : Fin 3) :
    (∑ t, chance s c t * hit j t) = s * c j := by
  simp only [hit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem sum_mass_count (s : ℝ) (c : Fin 3 → ℝ) (A : Finset T) (j : Fin 3) :
    (∑ ω, mass s c ω * count A j ω) = s * A.card * c j := by
  change (∑ ω, mass s c ω * ∑ a ∈ A, hit j (ω a)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_mass_eval s c _ (hit j),sum_chance_hit,Finset.sum_const,nsmul_eq_mul]
  ring

theorem sum_mass_count_centered_sq (s : ℝ) (c : Fin 3 → ℝ) (A : Finset T) (j : Fin 3) :
    (∑ ω, mass s c ω * (count A j ω - s * A.card * c j)^2) =
      s * A.card * c j * (1 - s * c j) := by
  let g (t : Option (Fin 3)) := hit j t - s * c j
  have hg : (∑ t, chance s c t * g t) = 0 := by
    simp only [g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sum_chance_hit,
      sum_chance,one_mul,sub_self]
  have hsq : (∑ t, chance s c t * (g t * g t)) = s * c j * (1 - s * c j) := by
    have he (t) : chance s c t * (g t * g t) =
        chance s c t * hit j t * (1 - s * c j) - chance s c t * g t * (s * c j) := by
      simp only [g,hit]
      split <;> ring
    simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,sum_chance_hit,hg,zero_mul,sub_zero]
  have hd (ω : T → Option (Fin 3)) :
      count A j ω - s * A.card * c j = ∑ a ∈ A, g (ω a) := by
    simp only [count,g,hit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  have hv : (∑ ω, mass s c ω * (∑ a ∈ A, g (ω a))^2) =
      ∑ _a ∈ A, s * c j * (1 - s * c j) := by
    simp only [sq,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem a ha]
    · exact (sum_mass_eval s c a (fun t => g t * g t)).trans hsq
    · intro b _ hba
      rw [sum_mass_pair s c hba.symm g g,hg,zero_mul]
  simp only [hd,hv,Finset.sum_const,nsmul_eq_mul]
  ring

variable {s : ℝ} {c : Fin 3 → ℝ} {A : Finset T}

theorem sum_mass_count_ratio_sq (hs : 0 < s) (c : Fin 3 → ℝ) (hA : A.Nonempty) (j : Fin 3) :
    (∑ ω, mass s c ω * (count A j ω / (s * A.card) - c j)^2) =
      c j / (s * A.card) * (1 - s * c j) := by
  have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hd (ω) : count A j ω / (s * A.card) - c j =
      (count A j ω - s * A.card * c j) / (s * A.card) := by field_simp
  simp only [hd,div_pow,← mul_div_assoc,← Finset.sum_div,sum_mass_count_centered_sq]
  field_simp

theorem sum_mass_abs_count_le (hs : 0 < s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (hA : A.Nonempty) (j : Fin 3) :
    (∑ ω, mass s c ω * |count A j ω / (s * A.card) - c j|) ≤
      Real.sqrt (c j / (s * A.card)) := by
  let D (ω) := count A j ω / (s * A.card) - c j
  have hn (ω : T → Option (Fin 3)) := mass_nonneg hs.le hc hle ω
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun ω => mass s c ω * |D ω|) (f := mass s c) (g := fun ω => mass s c ω * (D ω)^2)
    (fun ω _ => hn ω) (fun ω _ => mul_nonneg (hn ω) (sq_nonneg _)) (fun ω _ => by
      rw [mul_pow,sq_abs,sq (mass s c ω),mul_assoc])
  dsimp only [D] at hcs
  rw [sum_mass,one_mul,sum_mass_count_ratio_sq hs c hA j] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right
    (div_nonneg (hc j) (mul_nonneg hs.le (Nat.cast_nonneg _)))
    (sub_le_self _ (mul_nonneg hs.le (hc j)))))

theorem abs_sum_mass_count_mul_sub_le (hs : 0 < s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (hA : A.Nonempty) (j : Fin 3)
    (F : (T → Option (Fin 3)) → ℝ) {B : ℝ} (hF : ∀ ω, |F ω| ≤ B) :
    |(∑ ω, mass s c ω * (count A j ω / (s * A.card) * F ω)) -
      c j * ∑ ω, mass s c ω * F ω| ≤ Real.sqrt (c j / (s * A.card)) * B := by
  have hB := (abs_nonneg _).trans (hF (fun _ => none))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (sum_mass_abs_count_le hs hc hle hA j) hB))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hn := mass_nonneg hs.le hc hle ω
  rw [show mass s c ω * (count A j ω / (s * A.card) * F ω) - c j * (mass s c ω * F ω) =
    mass s c ω * (count A j ω / (s * A.card) - c j) * F ω by ring,
    abs_mul,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hF ω) (mul_nonneg hn (abs_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
