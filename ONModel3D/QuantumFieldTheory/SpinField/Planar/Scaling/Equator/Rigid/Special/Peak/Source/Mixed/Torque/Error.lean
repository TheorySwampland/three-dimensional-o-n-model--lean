module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Moves
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The secant step is negligible in physical units. First fix
the displacement, then absorb the leftover lattice segment into a
quadratic error at a fixed positive wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open Filter MeasureTheory Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Displacement (step)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Angular (secant moves)

variable {u : Ultrafilter ℕ} {N m w : ℕ → ℕ} {X Z : ℕ → Observable} {i : Fin 3}
    {h d : ℝ}

def error (X Z : ℕ → Observable) (w : ℕ → ℕ) (i : Fin 3) (h : ℝ) (n : ℕ) :=
  shift (w n • step i) (X n) - X n - h • Z n

private theorem ratios (hm : ∀ n, 0 < m n) (hm' : Tendsto (fun n => (m n:ℝ)/N n) u (𝓝 0))
    (hh : 0 < h) (hw : Tendsto (fun n => (w n:ℝ)/N n) u (𝓝 h)) :
    ∀ᶠ n in u, let k := w n / m n
      ((k:ℝ) * ((m n:ℝ)/N n) ≤ 2*h) ∧ |k * ((m n:ℝ)/N n)-h| ≤ h^2 := by
  have he : Tendsto (fun n => (↑(w n % m n : ℕ):ℝ)/N n) u (𝓝 0) :=
    squeeze_zero (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ (hm n)).le)
        (Nat.cast_nonneg _)) hm'
  have ht : Tendsto (fun n => (↑(w n / m n:ℕ):ℝ) * ((m n:ℝ)/N n)) u (𝓝 h) := by
    have ht := hw.sub he
    rw [sub_zero] at ht
    refine ht.congr fun n => ?_
    have hx := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (w n) (m n))
    rw [Nat.cast_add,Nat.cast_mul] at hx
    rw [← sub_div,← mul_div_assoc]
    exact congrArg (· / (N n:ℝ)) (by linarith only [hx])
  have hv := (ht.sub_const h).abs
  rw [sub_self,abs_zero] at hv
  exact (ht.eventually_le_const (by linarith only [hh] : h < 2*h)).and
    (hv.eventually_le_const (sq_pos_of_pos hh))

private theorem supported (hn : Tendsto N u atTop) (hd : 0 < d) (hh : h < d/3)
    (hw : Tendsto (fun n => (w n:ℝ)/N n) u (𝓝 h)) :
    ∀ᶠ n in u, ∀ X Z : Observable, DependsOn X (box ⌊d/3*N n⌋₊ : Set Site) →
      DependsOn Z (box ⌊d*N n⌋₊ : Set Site) →
      DependsOn (shift (w n • step i) X - X - h • Z) (box ⌊d*N n⌋₊ : Set Site) := by
  have ha : 0 < d/3 := by positivity
  filter_upwards [Angular.multiple_order hn hw 1 ha (by simpa using hh),
    Angular.multiple_order hn (radius_limit hn ha) 2 hd (by push_cast; linarith only [hd])]
    with n hv hr X Z hx hz
  rw [one_mul] at hv
  have hw' := Angular.shifted_support hx (Cut.box_subset hv.le (Gap.Tower.Secant.step_box i (w n)))
  have hl := dependsOn_box_mono (by omega : ⌊d/3*N n⌋₊+⌊d/3*N n⌋₊ ≤ ⌊d*N n⌋₊) hw'
  have hk := dependsOn_box_mono (by omega : ⌊d/3*N n⌋₊ ≤ ⌊d*N n⌋₊) hx
  intro σ τ he
  simp only [Pi.sub_apply,Pi.smul_apply,hl he,hk he,hz he]

set_option maxHeartbeats 1000000 in
theorem priced (hn : Tendsto N u atTop)
    (hx : PowerPrice u N X 3) (hm : ∀ n, 0 < m n)
    (hm' : Tendsto (fun n => (m n:ℝ)/N n) u (𝓝 0))
    (hz : PowerPrice u N (secant N m X i) 4) (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w : ℕ → ℕ,
      Tendsto (fun n => (w n:ℝ)/N n) u (𝓝 h) →
      Priced ↑u (fun n => ⌊d*N n⌋₊) (error X (secant N m X i) w i h) (C*h^2) := by
  obtain ⟨A,hA,ha⟩ := moves Current.bounded_twist hn hx d hd
  obtain ⟨B,hB,hb⟩ := moves Current.bounded_twist hn hz d hd
  obtain ⟨_,_,hx⟩ := hx
  obtain ⟨D,hD,hz⟩ := hz
  refine ⟨A+4*B+D/d^4,by positivity,?_⟩
  have hs : Tendsto (fun h : ℝ => h^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        (tendsto_id (x := 𝓝 (0:ℝ)))).pow 2
    filter_upwards [self_mem_nhdsWithin] with h hh using sq_pos_of_pos hh
  have ht : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul 2
    filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos zero_lt_two hh
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < d/3),hs.eventually ha,ht.eventually hb]
    with h hh hr hs w hw
  have hh' := hh.1
  filter_upwards [hr,hs,hx (d/3) (by positivity),hz _ hd,
    supported (i := i) hn hd hh.2 hw,ratios hm hm' hh' hw,hn.eventually_gt_atTop 0,
    Angular.multiple_order hn hm' 1 (sq_pos_of_pos hh') (by simp; positivity),
    Angular.multiple_order hn hw 1 (by positivity : 0 < 2*h) (by simp; linarith)]
    with n hr hs hx hz hsup hrat hn' hm₁ hw₁
  rw [one_mul] at hm₁ hw₁
  refine ⟨((hx.1.translate _).sub hx.1).sub (hz.1.smul _),hsup _ _ hx.2.1 hz.2.1,?_⟩
  have he : ((m n:ℝ)/N n) • secant N m X i n = shift (m n • step i) (X n) - X n := by
    rw [secant,smul_smul,div_mul_div_cancel₀ (show (N n:ℝ) ≠ 0 by positivity),div_self (Nat.cast_ne_zero.mpr (hm n).ne'),one_smul]
  have hr' := hr _ (Cut.box_subset ((Nat.mod_lt (w n) (hm n)).le.trans hm₁.le)
    (Gap.Tower.Secant.step_box i (w n % m n)))
  have hp := walk_bound hx.1 hz.1 (by positivity) he hr' (w n / m n)
    (fun a hle => hs _ (Cut.box_subset (hle.trans ((Nat.mod_add_div _ _).le.trans hw₁.le))
      (Gap.Tower.Secant.step_box i a))) h
  rw [Nat.mod_add_div] at hp
  refine hp.trans (le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hrat.1 (by positivity)))
    (mul_le_mul hrat.2 hz.2.2 (prediction_nonneg _ _) (sq_nonneg _))) (le_of_eq ?_))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
