module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Variation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Start

/-! Transfer one difference of even shifts to the averaging weight, slow/fine.md (6).
Only one difference is needed for the full box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model

variable {K s d : ℕ} {θ : Site →₀ ℝ} {v : Site}

/-- The first difference of a finitely supported weight. -/
def diff (v : Site) (θ : Site →₀ ℝ) : Site →₀ ℝ :=
  θ.equivMapDomain (Equiv.addRight v) - θ

theorem diff_apply (z : Site) : diff v θ z = θ (z - v) - θ z := by
  rw [diff, Finsupp.sub_apply, Finsupp.equivMapDomain_apply]
  rfl

/-- A difference can be placed on either the weight or the reading. -/
theorem avg_diff {Ω : Type} {m : Site → Ω → Ω} (hm : ∀ z w σ, m z (m w σ) = m (w + z) σ)
    (F : Ω → ℝ) :
    avg m (diff v θ) F = avg m θ (fun σ => F (m v σ) - F σ) := by
  funext σ
  change (θ.equivMapDomain (Equiv.addRight v) - θ).sum (fun z a => a * F (m z σ)) = _
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_equivMapDomain]
  simp only [Finsupp.sum, avg, hm, mul_sub, sum_sub_distrib]
  rfl

theorem avg_diff_amp {N : ℕ+} (i j : Fin N) (x : Site) :
    avg Model.move (diff v θ) (amp i j x) =
      fun σ => avg Model.move θ (amp i j (x + v)) σ - avg Model.move θ (amp i j x) σ := by
  have hm (z w : Site) (σ : SpinConfiguration N) : Model.move z (Model.move w σ) = Model.move (w + z) σ := by
    funext y
    simp only [Model.move, add_assoc, add_comm z w]
  rw [avg_diff hm, avg_sub]
  rfl

/-- The two translated supports lie in the cube of double radius. -/
theorem diff_support (h : Table.Smooth.IsSmoothing K s θ)
    (hv : ∀ c, |v c| ≤ (s:ℤ)) (z : Site) (hz : z ∈ (diff v θ).support) (c : Fin 3) :
    |z c| ≤ ((2 * s : ℕ):ℤ) := by
  rw [Finsupp.mem_support_iff, diff_apply] at hz
  by_cases h0 : θ z = 0
  · rw [h0, sub_zero] at hz
    have h1 := abs_le.mp (h.support _ hz c).2
    have h2 := abs_le.mp (hv c)
    rw [Pi.sub_apply] at h1
    rw [abs_le]
    omega
  · exact (h.support _ h0 c).2.trans (by omega)

theorem diff_sup (h : Table.Smooth.IsSmoothing K s θ) (v z : Site) :
    |diff v θ z| ≤ 128 * (K:ℝ)^9 / s^3 := by
  rw [diff_apply]
  exact (abs_sub _ _).trans ((add_le_add (h.sup _) (h.sup _)).trans_eq (by ring))

theorem diff_mass (h : Table.Smooth.IsSmoothing K s θ)
    (hv : ∀ c, Even (v c) ∧ |v c| ≤ (d:ℤ)) :
    ∑ z ∈ (diff v θ).support, |diff v θ z| ≤ 96 * (K:ℝ)^5 * d / s := by
  simpa only [diff_apply, sub_eq_add_neg] using (variation h hv).neg (diff v θ).support

/-- A high row applied before a convolution can be moved to the convolution.
The zero offset need not be retained. -/
theorem avg_high {N : ℕ+} (i j : Fin N) {o : Site} {k : ℕ} {b : ℝ}
    {H : Site → Site → ℝ} (h : High o d k b H) (hk : 0 < k) (x : Site)
    (θ : Site →₀ ℝ) (σ : SpinConfiguration N) :
    ∑ y ∈ cell o d x, H x y * avg Model.move θ (amp i j y) σ =
      ∑ z ∈ Table.Smooth.box d, H x (x + z) * avg Model.move (diff z θ) (amp i j x) σ := by
  rw [h.toLocal.sum_offset]
  simp only [avg_diff_amp, add_sub_cancel, mul_sub, sum_sub_distrib, ← sum_mul, h.kill_const hk,
    zero_mul, sub_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
