module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Scale.Basic

/-! Ordinary labelled ends. A fixed opposite pair is separated, while
an endpoint integrated over a cube can also lie next to its partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram
open XY (evaluation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}

/-- Only fixed opposite ends need a separation condition. -/
def Apart (s : ℕ) : Slot → Slot → Prop
  | .fixed x, .fixed y => (s : ℝ) ≤ dist x y
  | _, _ => True

theorem Apart.symm {a b : Slot} (h : Apart s a b) : Apart s b a := by
  cases a <;> cases b <;> simp_all only [Apart, dist_comm]

def Ordinary (s : ℕ) (P N : List Slot) : Prop :=
  ∀ a ∈ P, ∀ b ∈ N, Apart s a b

theorem Ordinary.symm {P N : List Slot} (h : Ordinary s P N) : Ordinary s N P :=
  fun b hb a ha => (h a ha b hb).symm

theorem reading_exchange (hν : IsFreeBoundaryState betaChi ν)
    (s : ℕ) (a : Slot) (P N : List Slot) :
    reading ν s 1 (a::P) N ≤ cut N (fun b Q =>
      reading ν s 1 P Q * reading ν s 1 [a] [b]) := by
  have he (x : Site) := exchange hν s (evaluation x) 1 x [] [] (by simp) P N [] []
  simp only [reading_empty, corr_one, mul_one, one_mul, div_self', cut_nil, zero_add,
    add_zero] at he
  rw [reading_pos]
  simp only [one_mul]
  refine (avg_mono (s := s) (a := a) he).trans_eq ?_
  rw [avg_cut]
  apply cut_congr
  intro b Q _
  rw [mul_avg, reading_pos ν s 1 a]
  simp only [one_mul]

/-- This estimate needs no hypothesis on the two centers. -/
theorem window_pair (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (a : Slot) (p : Site),
      reading ν s 1 [a] [.window p] ≤ C * magnetic ν s := by
  obtain ⟨C,hC,h⟩ := magnetic_sum hν
  refine ⟨C,hC,fun s hs a p => ?_⟩
  rw [reading_pair hν]
  refine (avg_mono (g := fun _ => C * magnetic ν s) ?_).trans_eq (avg_const _ _ _)
  intro x
  rw [avg_window, magnetic, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h s hs x p) (volume_pos _).le

theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 0 < s → ∀ a b : Slot, Apart s a b →
      reading ν s 1 [a] [b] ≤ C * magnetic ν s := by
  obtain ⟨A,_,ha⟩ := window_pair hν
  obtain ⟨B,_,hb⟩ := magnetic_far hν 1
  refine ⟨max 1 (max A B), le_max_left _ _,fun s hs a b h => ?_⟩
  have hm := (magnetic_pos hν s).le
  have hw (c : Slot) (p : Site) : reading ν s 1 [c] [.window p] ≤
      max 1 (max A B) * magnetic ν s :=
    (ha s hs c p).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hm)
  cases b with
  | window p => exact hw _ _
  | fixed y =>
    cases a with
    | window p =>
      rw [reading_flip, inv_one]
      exact hw _ _
    | fixed x =>
      rw [reading_pair hν, avg_fixed, avg_fixed]
      exact (hb s hs x y (by rw [Nat.cast_one, one_mul]; exact h)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hm)

theorem ordinary_of_pairs (hν : IsFreeBoundaryState betaChi ν) {T : ℝ} (ht : 0 ≤ T)
    {P N : List Slot} (h : ∀ a ∈ P, ∀ b ∈ N, reading ν s 1 [a] [b] ≤ T)
    (hl : P.length = N.length) :
    reading ν s 1 P N ≤ P.length.factorial * T ^ P.length := by
  induction P generalizing N with
  | nil =>
    have he : N = [] := List.length_eq_zero_iff.mp hl.symm
    simp [he]
  | cons a P ih =>
    refine (reading_exchange hν s a P N).trans ?_
    rw [List.length_cons, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    refine (cut_bound (L := N) (C := (P.length.factorial * T^P.length) * T) ?_).trans_eq ?_
    · intro b Q hb
      have hi : b ∈ N := hb.mem_iff.mpr List.mem_cons_self
      have hq : P.length = Q.length := Nat.succ.inj (hl.trans hb.length_eq)
      have hsub (c : Slot) (hc : c ∈ Q) : c ∈ N := hb.mem_iff.mpr (List.mem_cons_of_mem _ hc)
      exact mul_le_mul (ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (hsub y hy)) hq)
        (h a List.mem_cons_self b hi) (reading_nonneg hν _ _ _ _) (by positivity)
    · rw [← hl, List.length_cons]
      ring

theorem ordinary_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 0 < s → ∀ P N : List Slot, Ordinary s P N →
      P.length = N.length →
      reading ν s 1 P N ≤ P.length.factorial * (C * magnetic ν s) ^ P.length := by
  obtain ⟨C,hC,h⟩ := pair_bound hν
  refine ⟨C,hC,fun s hs P N ho hl => ?_⟩
  exact ordinary_of_pairs hν (mul_nonneg (zero_le_one.trans hC) (magnetic_pos hν s).le)
    (fun a ha b hb => h s hs a b (ho a ha b hb)) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
