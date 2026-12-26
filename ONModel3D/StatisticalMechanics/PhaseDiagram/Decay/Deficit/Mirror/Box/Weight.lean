module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Choice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Spread

/-! The label weight on a code. Summing the fine offsets has bounded cost, including the diagonal of the row kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {B g W R k K : ℕ} {ε b : ℝ} {A : Layout B f} {r : Fin n → Fin B}
  {z : Tag f n → Mark}

def envelope (A : Layout B f) (b : ℝ) (r : Fin n → Fin B) : Tag f n → Site × ℤ → ℝ :=
  Sum.elim
    (fun e y => (if 0 = y.1 then 1 else 0) + ((2+b)*b) / (A.c e:ℝ)^3)
    (fun e y => b / (A.d (r e):ℝ)^3 * |A.a y.2|)

theorem envelope_nonneg (A : Layout B f) (hb : 0 ≤ b) (r : Fin n → Fin B) (a : Tag f n)
    (y : Site × ℤ) : 0 ≤ envelope A b r a y := by
  cases a <;> simp only [envelope, Sum.elim_inl, Sum.elim_inr]
  · split <;> positivity
  · positivity

theorem coeff_le (h : A.Good g W R k K ε b) (r : Fin n → Fin B) (a : Tag f n) (m : Mark) :
    |A.coeff r a m| ≤ envelope A b r a (pack A.p W a m).2 := by
  cases a with
  | inl e =>
    change |A.gram e m.1 m.2.1| ≤
      (if 0 = m.2.1 - m.1 then 1 else 0) + ((2+b)*b) / (A.c e:ℝ)^3
    simp only [show (0 : Site) = m.2.1 - m.1 ↔ m.1 = m.2.1 by rw [eq_comm, sub_eq_zero, eq_comm]]
    exact (h.gram e).abs_le _ _
  | inr e =>
    change |A.E (r e) m.1 m.2.1 * A.a m.2.2| ≤ b / (A.d (r e):ℝ)^3 * |A.a m.2.2|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((h.layers.projection h.shift.one_le _).bound _ _) (abs_nonneg _)

theorem weight_le (h : A.Good g W R k K ε b) {u : Tag f n → Mark}
    (hu : code A.p W D z = u) (r : Fin n → Fin B) :
    |∏ a ∈ D, A.coeff r a (z a)| ≤ ∏ a ∈ D, envelope A b r a (u a).2 := by
  rw [abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => ?_
  rw [← packed hu ha]
  exact coeff_le h r a _

theorem fine_total (h : A.Good g W R k K ε b) (r : Fin n → Fin B) (e : Fin f) :
    ∑ y ∈ extras A K (Sum.inl e : Tag f n), envelope A b r (.inl e) y ≤
      1 + 27 * ((2+b)*b) := by
  have hb : 0 ≤ b := zero_le_one.trans h.shift.one_le
  have hd : 1 ≤ (A.c e:ℝ) := by exact_mod_cast (h.gram e).side
  have h0 : (0:Site) ∈ Table.Smooth.box (A.c e) := Cumulant.Model.mem_box.2 (by simp)
  simp only [extras, envelope, Sum.elim_inl, sum_product, sum_singleton]
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left h0, sum_const, nsmul_eq_mul, Cumulant.Model.card_cube]
  push_cast
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show 2 * (A.c e:ℝ) + 1 ≤ 3 * A.c e by linarith) 3)
      (show 0 ≤ (2+b)*b / (A.c e:ℝ)^3 by positivity)).trans_eq ?_)
  field_simp
  ring

theorem coarse_total (h : A.Good g W R k K ε b) (r : Fin n → Fin B) (e : Fin n) :
    ∑ y ∈ extras A K (Sum.inr e : Tag f n), envelope A b r (.inr e) y ≤
      27 * (b^2 / (A.d (r e):ℝ)^3) := by
  have hb : 0 ≤ b := zero_le_one.trans h.shift.one_le
  simp only [extras, envelope, Sum.elim_inr, sum_product, ← mul_sum, sum_const, nsmul_eq_mul,
    Cumulant.Model.card_cube]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.shift.bound (by positivity)) (by positivity)).trans_eq ?_
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
