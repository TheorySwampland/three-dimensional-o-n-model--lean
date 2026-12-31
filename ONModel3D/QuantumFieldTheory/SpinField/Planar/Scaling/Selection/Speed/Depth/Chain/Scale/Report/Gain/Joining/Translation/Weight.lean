module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Gather the separate microscopic menu estimates through any fixed Taylor degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Real (exp)
open Metric

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {v : A → ℂ → ℂ} {δ K : ℝ}

/-- The finite and infinite spatial iterations need only agree coefficient by coefficient. -/
def Weights (T : ℕ → Tilt A) (v : A → ℂ → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m →
    ∀ x ∈ window n, ∀ u, |jet ((T m).u x u) k - jet (v u) k| ≤ C * exp (-c*m)

theorem exp_compare {c d : ℝ} (h : c ≤ d) (m : ℕ) : exp (-d*m) ≤ exp (-c*m) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))

theorem Weights.all (h : Weights T v) (k : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ window n,
      ∀ j : ℕ, 0 < j → j ≤ k → ∀ u, |jet ((T m).u x u) j - jet (v u) j| ≤ exp (-c*m) := by
  induction k with
  | zero =>
    exact ⟨1,one_pos,.of_forall fun _ _ _ _ _ _ hj hj' => (not_lt.mpr hj' hj).elim⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨C,_,d,hd,hb⟩ := h (k+1)
    refine ⟨min c (d/2),lt_min hc (half_pos hd),?_⟩
    filter_upwards [he,hb,absorb (show -d < -(d/2) by linarith) C]
      with m hm hn ht n hnm x hx j hj hkj u
    rcases Nat.eq_or_lt_of_le hkj with h' | h'
    · subst j
      exact ((hn n hnm x hx u).trans ht).trans (exp_compare (min_le_right ..) m)
    exact (hm n hnm x hx j hj (Nat.le_of_lt_succ h') u).trans (exp_compare (min_le_left ..) m)

theorem weight_size (hd : ∀ m, (T m).Disk δ K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x j, j ≤ k → ∀ u, |jet ((T m).u x u) j| ≤ exp (ε*m) := by
  let R := min 1 (δ/2)
  have hr : 0 < R := lt_min one_pos (half_pos (hd 0).pos)
  have hs : R < δ := (min_le_right ..).trans_lt (half_lt_self (hd 0).pos)
  have he : R ≤ 1 := min_le_left ..
  filter_upwards [absorb hε (K/R^k)] with m hm x j hj u
  refine (jet_cap ((hd m).smooth x u) hr hs he (hd m).price ?_ (Real.exp_pos _).le j hj).trans hm
  intro z hz
  have hn : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
  refine ((hd m).bound x u z (sphere_subset_ball hs hz)).trans ?_
  rw [hn,zero_mul,Real.exp_zero,mul_one]
  exact mul_le_of_le_one_right (hd m).price he

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

theorem precision {s : ℝ} (h : Tube T s) (hc : CauchyRate T)
    (hd : ∀ m, (T m).Disk δ K) (hw : Weights T v) :
    Precision (fun m => (T m).removal) (series T) (fun j u => jet (v u) j) where
  size p k ε hε := by
    filter_upwards [h.small p k hε,weight_size hd k hε] with m hm hn n he
    refine ⟨fun r hr f hf => ?_,fun x _ j _ hj u => hn x j hj u⟩
    rw [(T m).read_eq ∅ hf.choose_spec.2.2 r]
    exact hm n he r hr hf
  close p k := by
    obtain ⟨c,hc',he⟩ := hc.close p k
    obtain ⟨d,hd',hb⟩ := hw.all k
    refine ⟨min c d,lt_min hc' hd',?_⟩
    filter_upwards [he,hb] with m hm hn n hnm
    refine ⟨fun r hr f hf => ?_,fun x hx j hj hj' u =>
      (hn n hnm x hx j hj hj' u).trans (exp_compare (min_le_right ..) m)⟩
    rw [(T m).read_eq ∅ hf.choose_spec.2.2 r]
    exact (hm n hnm r hr hf).trans (exp_compare (min_le_left ..) m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
