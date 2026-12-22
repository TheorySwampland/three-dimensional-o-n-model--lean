module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Average

/-! The same averaged charge controls the ordinary incoming response
and every shifted three-point term on a child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ Z a : ℝ} {i k : ℕ}
    {x t o w : Site} {J : State} {A : Finset Site}

def due (J : State) (w : Site) (a M : ℝ) (B : Finset Site) (x : Site) :=
  charge J w a M B x / M

theorem due_nonneg (J : State) (w : Site) (ha : 0 ≤ a) {M : ℝ} (hm : 0 ≤ M)
    (B : Finset Site) (x : Site) : 0 ≤ due J w a M B x :=
  div_nonneg (charge_nonneg _ _ ha hm _ _) hm

theorem pair_due (J : State) (w : Site) (ha : 0 ≤ a) {M : ℝ} (hm : 0 < M)
    (B : Finset Site) (x : Site) : a * J.pair x w ≤ due J w a M B x := by
  rw [due,le_div_iff₀ hm,charge]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg ha (J.nonneg _))

theorem density_inside (hν : IsFreeBoundaryState betaChi ν)
    (hx : x ∈ block o i) (ht : t ∈ block o i) (hd : (2:ℝ)^(i-k) ≤ dist t x) :
    boxDensity ν (radius (t-x)) / boxSum ν (2^i) ≤ ((2:ℝ)^k)^3 / ((2:ℝ)^i)^3 := by
  have hr : radius (t-x) ≤ 2^i := by
    have hu := (radius_sub t x).trans_lt (block_dist hx ht)
    exact_mod_cast hu.le
  have hl : (2:ℝ)^i ≤ (2:ℝ)^k * radius (t-x) := by
    rw [radius_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp := boxSum_pos hν (2^i)
  have hq : 0 < (radius (t-x):ℝ) := by
    rw [radius_sub]
    exact lt_of_lt_of_le (by positivity) hd
  rw [boxDensity,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul (boxSum_mono hν hr)
    (pow_le_pow_left₀ (by positivity) hl 3) (by positivity) hp.le
  ring_nf at hu ⊢
  exact hu

theorem visit_due (hν : IsFreeBoundaryState betaChi ν) (hc : Column ν ρ k Z)
    (hZ : 0 ≤ Z) (h : Interior ν J A) (hb : block o i ⊆ A) (ha : 0 ≤ a) (w : Site)
    (hx : x ∈ block o i) (ht : t ∈ block o i) (hd : (2:ℝ)^(i-k) ≤ dist t x) :
    a * J.visit x w t ≤
      1024 * Z * ((2:ℝ)^k)^3 * width ν ρ i *
        due J w a (duration ν ρ i) (block o i) x := by
  have hm := duration_pos hν ρ i
  have hc' := average hν hc h hb hx ha w hd
    (h.pair x (hb hx) t (hb ht)) (fun z hz => h.visit x (hb hx) t (hb ht) z (hb hz))
  refine hc'.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (density_inside hν hx ht hd) (by positivity))
      (charge_nonneg _ _ ha hm.le _ _)).trans_eq ?_)
  have hw := width_pos hν ρ i
  rw [due]; unfold duration
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
