module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
public import Mathlib.MeasureTheory.Integral.Pi

/-! Near coincidences in the two local magnetic tables of
`heated/local.md` (6). Work in unit window coordinates. Spending any
part of the gap between `4Δ` and three on a single coincident pair
suffices, since the remaining product is integrable independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal

open Filter MeasureTheory Set QFTInfra.Foundation

abbrev Positions (J : Type) := J → Point 2 × Point 2

variable {J : Type} [Fintype J]

/-- Each coordinate indexes one leg in the first table and its
counterpart in the second. -/
def gap (z : Positions J) (i : J) : ℝ := ‖(z i).1 - (z i).2‖

def cost (p : ℝ) (z : Positions J) : ℝ := ∏ i, gap z i ^ (-p)

def envelope (q : ℝ) (z : Positions J) : ℝ := ∏ i, (1 + gap z i ^ (-q))

def domain (K : J → Set (Point 2 × Point 2)) : Measure (Positions J) :=
  Measure.pi fun i => volume.restrict (K i)

variable {p q r : ℝ} {z : Positions J}

omit [Fintype J] in
theorem gap_nonneg (z : Positions J) (i : J) : 0 ≤ gap z i := norm_nonneg _

theorem envelope_nonneg (q : ℝ) (z : Positions J) : 0 ≤ envelope q z :=
  Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (Real.rpow_nonneg (gap_nonneg z i) _)

theorem integrable {K : J → Set (Point 2 × Point 2)}
    (hk : ∀ i, IsCompact (K i)) (hq : 0 < q) (h₃ : q < 3) :
    Integrable (envelope q) (domain K) :=
  Integrable.fintype_prod (f := fun _ (x : Point 2 × Point 2) => 1 + ‖x.1 - x.2‖ ^ (-q))
    (fun i => Collision.integrableOn_envelope hq h₃ (hk i))

private theorem factor (hp : 0 < p) (hpq : p < q) {d : ℝ} (hd : 0 ≤ d) :
    d ^ (-p) ≤ 1 + d ^ (-q) := by
  rcases hd.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
    positivity
  rcases le_total d 1 with hd' | hd'
  · exact (Real.rpow_le_rpow_of_exponent_ge h hd' (neg_le_neg hpq.le)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (Real.rpow_le_one_of_one_le_of_nonpos hd' (neg_nonpos.mpr hp.le)).trans
    (le_add_of_nonneg_right (by positivity))

theorem le_envelope (hp : 0 < p) (hpq : p < q) (z : Positions J) :
    cost p z ≤ envelope q z :=
  Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (gap_nonneg z i) _)
    (fun i _ => factor hp hpq (gap_nonneg z i))

private theorem near_factor (hp : 0 < p) (hpq : p < q) {d : ℝ}
    (hd : 0 ≤ d) (h : d ≤ r) :
    d ^ (-p) ≤ r ^ (q-p) * (1 + d ^ (-q)) := by
  have hr := hd.trans h
  rcases hd.eq_or_lt with he | he
  · rw [← he, Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
    positivity
  calc
    _ = d ^ (q-p) * d ^ (-q) := by rw [← Real.rpow_add he]; ring_nf
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hd h (sub_nonneg.mpr hpq.le))
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)

/-- One close pair earns a power of the separation cutoff. The index can
depend on the points, so a union over possible near pairs costs nothing. -/
theorem near (hp : 0 < p) (hpq : p < q) (h : ∃ i, gap z i ≤ r) :
    cost p z ≤ r ^ (q-p) * envelope q z := by
  classical
  obtain ⟨i, hi⟩ := h
  have hr := (gap_nonneg z i).trans hi
  unfold cost envelope
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => 1 + gap z j ^ (-q)) (Finset.mem_univ i), ← mul_assoc]
  refine mul_le_mul (near_factor hp hpq (gap_nonneg z i) hi)
    (Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (gap_nonneg z j) _)
      (fun j _ => factor hp hpq (gap_nonneg z j))) ?_ ?_
  · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (gap_nonneg z j) _
  · have := gap_nonneg z i
    positivity

/-- The two-copy singular exponent leaves enough room for a fixed
arbitrarily costly polynomial estimate below a finer cutoff. -/
theorem select {Δ M : ℝ} (h₃ : Δ < 3/4) :
    ∃ q D : ℝ, 4*Δ < q ∧ q < 3 ∧ 0 < D ∧ M + 11 ≤ D * (q - 4*Δ) := by
  obtain ⟨q, hq, hq'⟩ := exists_between (show 4*Δ < 3 by linarith)
  refine ⟨q, (|M| + 11) / (q - 4*Δ), hq, hq', div_pos (by positivity)
    (sub_pos.mpr hq), ?_⟩
  rw [div_mul_cancel₀ _ (sub_pos.mpr hq).ne']
  exact add_le_add_left (le_abs_self _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal
