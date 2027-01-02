module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two separate dyadic catalogs use additional equally scaled labels at all sufficiently small common spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Refined.Congruence (Test count)
open Refined.Dyadic (step Spaced)
open scoped Classical Topology

variable {s α b i o t t' a a' q m R R' : ℝ} {c : ℂ}
    {K K' : Finset (ℂ × ℝ)} {j k : ℕ}

open Swap (Clearance collision width ready)

theorem offset (hb : 0 < b) (hl : b < 2) (hc : ‖c‖ ≤ 2) (hα : 0 < α) (hu : α*b < 2)
    (hR : 24 ≤ R) (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (hR' : 24 ≤ R') (hr' : ∀ i ∈ K', ‖i.1‖ ≤ R' ∧ i.2 ≤ R') :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a ∈ Icc s (2*s), Spaced K a →
      ∀ a' ∈ Icc (α*s) (2*(α*s)), Spaced K' a' →
      ∃ m, Clearance K c b false a m s R ∧
        Clearance K' 0 (α*b) false a' (α*m) (α*s) R' := by
  let C : ℝ := (K.card+39:ℝ)*39 + (K'.card+39:ℝ)*39/α^2
  let L := max (1:ℝ) (α^3)
  have hC : 0 < C := by unfold C; positivity
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/100/α by positivity)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < (1/(5*L))/C by positivity)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < b/5 by positivity))] with s hs hv hv' hw hi a ha hk a' ha' hk'
  change 0 < s at hs
  change s < 1/100 at hv
  change s < 1/100/α at hv'
  change s < b/5 at hi
  have hh := (lt_div_iff₀' hα).mp hv'
  have he : (Fintype.card (Test s K ⊕ Test (α*s) K'):ℝ)*s^3 ≤ 1/(5*L) :=
    (count_two K K' hα hs (by linarith only [hv]) (by linarith only [hh])).trans
      ((lt_div_iff₀' hC).mp hw).le
  let P : Test s K ⊕ Test (α*s) K' → ℝ → Prop := Sum.elim
    (collision K c b false s a) (fun j m => collision K' 0 (α*b) false (α*s) a' j (α*m))
  obtain ⟨m,hm,h⟩ := dodge (P := P) hs hL he (by
    rintro (j|j) x y hx hy
    · refine (Swap.width hb K c false s a j x y hx hy).trans ?_
      have h : 1 ≤ L := le_max_left ..
      linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ s^4)]
    have h := Swap.width (mul_pos hα hb) K' 0 false (α*s) a' j _ _ hx hy
    change |α*x-α*y| ≤ _ at h
    rw [← mul_sub,abs_mul,abs_of_pos hα] at h
    apply (mul_le_mul_iff_right₀ hα).mp
    have hn : α^3 ≤ L := le_max_right ..
    linarith only [h,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ α*s^4)])
  have hm' : α*m ∈ Icc (α*s) (2*(α*s)) :=
    ⟨mul_le_mul_of_nonneg_left hm.1 hα.le,by linarith only [mul_le_mul_of_nonneg_left hm.2 hα.le]⟩
  exact ⟨m,ready hb hl hc hs (by linarith only [hv]) hi.le ha hm hk hR hr (fun j => h (.inl j)),
    ready (mul_pos hα hb) hu (by norm_num) (mul_pos hα hs) (by linarith only [hh])
      (by linarith only [mul_le_mul_of_nonneg_left hi.le hα.le]) ha' hm' hk' hR' hr'
      (fun j => h (.inr j))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
