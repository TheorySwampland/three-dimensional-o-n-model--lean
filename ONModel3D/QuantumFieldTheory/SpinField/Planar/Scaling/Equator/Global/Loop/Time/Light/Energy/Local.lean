module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Leak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Heat-tested locality for the regularized finite transfer flow -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy

open Filter Complex
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)

theorem local_of_low {U : Ultrafilter ι} (hr' : Tendsto r U atTop)
    {X Y : Ultra.operators E} (hc : ∀ᶠ i in U, Commute (X.val i) (Y.val i))
    {b d C : ℝ} (hb : 0 < b) (hd : 0 < d) (hC : 0 ≤ C)
    (hl : ∀ᶠ i in U, ∀ s : ℝ, |s| ≤ d →
      let P := (profile A hp hn hr i).cut (b * r i)
      ‖P * (motion A hp hn hr).bracket X Y i s * P‖ ≤ C * |s|) :
    (motion A hp hn hr).Local U X Y := by
  let P (i : ι) := (profile A hp hn hr i).cut (b * r i)
  let L (i : ι) := 4 * ‖X.val i‖ * ‖Y.val i‖ * cap (r i)
  have hL (i : ι) : 0 ≤ L i :=
    mul_nonneg (by positivity) (cap_nonneg (hr i))
  refine (motion A hp hn hr).local_of_band U P L hd hC hL
    (fun i => (profile A hp hn hr i).cut_star _) (fun i => (profile A hp hn hr i).cut_norm _)
    hl ?_ ?_
  · filter_upwards [hc] with i hi
    intro s _
    exact (profile A hp hn hr i).bracket_bound hi (cap_nonneg (hr i)) (profile_bound A hp hn hr i) s
  · intro t ht
    obtain ⟨Kx, hx⟩ := X.property
    obtain ⟨Ky, hy⟩ := Y.property
    refine ⟨4 * |Kx| * |Ky|, by positivity, ?_⟩
    have hdecay : Tendsto (fun i => Real.exp (-(t * b * r i)) * cap (r i)) U (𝓝 0) :=
      (cap_limit (mul_pos ht hb)).comp hr'
    filter_upwards [hdecay.eventually_le_const (show (0 : ℝ) < 1 from zero_lt_one)] with i hi
    have htail := (profile A hp hn hr i).tail (b * r i) ht
    rw [show -t * (b * r i) = -(t * b * r i) by ring] at htail
    have hXY : 4 * ‖X.val i‖ * ‖Y.val i‖ ≤ 4 * |Kx| * |Ky| :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((hx i).trans (le_abs_self Kx)) (by positivity))
        ((hy i).trans (le_abs_self Ky)) (norm_nonneg _) (by positivity)
    calc
      _ ≤ Real.exp (-(t * b * r i)) * L i := mul_le_mul_of_nonneg_right htail (hL i)
      _ = (4 * ‖X.val i‖ * ‖Y.val i‖) * (Real.exp (-(t * b * r i)) * cap (r i)) := by
        dsimp only [L]
        ac_rfl
      _ ≤ (4 * |Kx| * |Ky|) * 1 :=
        mul_le_mul hXY hi (mul_nonneg (Real.exp_pos _).le (cap_nonneg (hr i))) (by positivity)
      _ = _ := mul_one _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy
end
