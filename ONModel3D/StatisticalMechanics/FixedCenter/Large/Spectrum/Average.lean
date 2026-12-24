module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Cube
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Slow

/-! Averages of periodic lattice functions over one period. They do not
change under translations, so a function which is small along every orbit of
one translation has a small average, center/predict.md, lines 56–80. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Angle (cube core)

variable {P : ℕ} {F G : Site → ℝ}

/-- The average over a cube whose side is a period. -/
def average (P : ℕ) (F : Site → ℝ) : ℝ := (∑ x ∈ cube P, F x) / P^3

/-- A function with the period `P` in every coordinate direction. -/
def Periodic {V : Type*} (P : ℕ) (F : Site → V) : Prop :=
  ∀ x z : Site, F (x + (P : ℤ) • z) = F x

theorem Periodic.shift {V : Type*} {F : Site → V} (hF : Periodic P F) (y : Site) :
    Periodic P (fun x => F (x + y)) := fun x z => by
  change F (x + (P : ℤ) • z + y) = F (x + y)
  rw [add_right_comm,hF]

theorem Periodic.comp {V W : Type*} {F : Site → V} (hF : Periodic P F) (g : V → W) :
    Periodic P (fun x => g (F x)) := fun x z => congrArg g (hF x z)

theorem average_shift (hP : 0 < P) (hF : Periodic P F) (y : Site) :
    average P (fun x => F (x + y)) = average P F := by
  have hp : (0 : ℤ) < P := by exact_mod_cast hP
  let r (x : Site) : Site := fun k => x k % P
  have hr (x : Site) : F (r x) = F x := by
    have h : x = r x + (P : ℤ) • fun k => x k / P := by
      funext k
      exact (Int.emod_add_mul_ediv (x k) P).symm
    conv_rhs => rw [h,hF]
  have hm (x : Site) : r x ∈ cube P := Angle.mem_cube.mpr fun k =>
    ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have hi {x : Site} (hx : x ∈ cube P) (u : Site) : r (r (x + u) - u) = x := by
    funext k
    have h := Angle.mem_cube.mp hx k
    change ((x k + u k) % P - u k) % P = x k
    rw [Int.emod_sub_emod,add_sub_cancel_right,Int.emod_eq_of_lt h.1 h.2]
  unfold average
  congr 1
  refine Finset.sum_nbij' (fun x => r (x + y)) (fun x => r (x - y)) (fun x _ => hm _)
    (fun x _ => hm _) (fun x hx => hi hx y) (fun x hx => ?_) fun x _ => (hr (x + y)).symm
  have h := hi hx (-y)
  rwa [sub_neg_eq_add,← sub_eq_add_neg] at h

theorem average_const (hP : 0 < P) (c : ℝ) : average P (fun _ => c) = c := by
  have hp : (P : ℝ)^3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hP.ne')
  rw [average,Finset.sum_const,Angle.card_cube,nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c hp

theorem average_mono (h : ∀ x, F x ≤ G x) : average P F ≤ average P G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem average_add (F G : Site → ℝ) :
    average P (fun x => F x + G x) = average P F + average P G := by
  unfold average
  rw [Finset.sum_add_distrib,add_div]

theorem average_mul (c : ℝ) (F : Site → ℝ) :
    average P (fun x => c * F x) = c * average P F := by
  unfold average
  rw [← Finset.mul_sum,mul_div_assoc]

theorem average_sum {X : Type*} (s : Finset X) (F : X → Site → ℝ) :
    average P (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, average P (F k) := by
  unfold average
  rw [Finset.sum_comm,Finset.sum_div]

/-- Average first along the orbit of a translation. -/
theorem average_orbit (hP : 0 < P) (hF : Periodic P F) (v : Site) {m : ℕ} (hm : 0 < m) {c : ℝ}
    (h : ∀ x, ∑ s ∈ Finset.range m, F (x + (s : ℤ) • v) ≤ c) : average P F ≤ c / m := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ hm',← average_const hP c]
  have hs : average P (fun x => ∑ s ∈ Finset.range m, F (x + (s : ℤ) • v)) =
      average P F * m := by
    refine (average_sum (X := ℕ) (Finset.range m) fun s x => F (x + (s : ℤ) • v)).trans
      ((Finset.sum_congr rfl fun (s : ℕ) _ => average_shift hP hF ((s : ℤ) • v)).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  rw [← hs]
  exact average_mono h

/-- Exactly one of `m` consecutive integers is divisible by `m`. -/
theorem sum_dvd (m : ℕ) (hm : 0 < m) (a : ℤ) :
    ∑ s ∈ Finset.range m, (if (m : ℤ) ∣ a + s then (1:ℝ) else 0) = 1 := by
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  let r := ((-a) % m).toNat
  have hr : (r : ℤ) = (-a) % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have hrm : r < m := by
    have := Int.emod_lt_of_pos (-a) hp
    omega
  have h0 : (m : ℤ) ∣ a + r := by
    refine ⟨-((-a) / m),?_⟩
    have h := Int.emod_add_mul_ediv (-a) m
    rw [hr]
    linarith only [h]
  have hd (s : ℕ) (hs : s < m) : (m : ℤ) ∣ a + s ↔ s = r := by
    refine ⟨fun h => ?_,fun h => h ▸ h0⟩
    have h1 : (m : ℤ) ∣ s - r := by
      have h2 := Int.dvd_sub h h0
      rwa [add_sub_add_left_eq_sub] at h2
    have h3 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hrm) fun s hs hne =>
    ite_eq_right (fun h => hne ((hd s (Finset.mem_range.mp hs)).mp h)),
    ite_eq_left ((hd r hrm).mpr rfl)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
