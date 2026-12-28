module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pull

/-! Iterate the measured transition across one doubling. Only
single energy levels are used and each lattice step count is exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber level)
open Positive.Cross (Frame)

variable {ι : Type*} {l : Filter ι} {N p q r : ι → ℕ} {P : Fiber}
    {C : Frame P l} {x y z : P.E} {t : ℝ} {T : ℝ → P.E →L[ℝ] P.E} {J : ℕ}

theorem Advances.comp (h : Advances C C p x y) (h' : Advances C C q y z) :
    Advances C C (fun i => p i + q i) x z := by
  have ht := Tendsto.add h h'
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  dsimp only
  rw [Nat.add_comm,pow_add]
  exact (dist_triangle _ _ _).trans
    (add_le_add (Positive.heat_le transition_bound _ _ _) le_rfl)

def Doubling (C : Frame P l) (N : ι → ℕ) (T : ℝ → P.E →L[ℝ] P.E) : Prop :=
  ∀ t > (0:ℝ), ∀ p : ι → ℕ, Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t) →
    ∀ e, ∀ x ∈ level P.heat e,
      Advances C C p (T t x) (T (2*t) (multiplier 1 e • x))

theorem distance_add (r J k : ℕ) : distance r (J+k) = 2^k * distance r J := by
  rw [Nat.add_comm,distance,distance,pow_add,mul_assoc]

theorem grid_time (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t)) (k : ℕ) :
    Tendsto (fun i => ((2^k * p i : ℕ):ℝ)/N i) l (𝓝 ((2:ℝ)^k * t)) := by
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc] using
    hp.const_mul ((2:ℝ)^k)

theorem Doubling.all (h : Doubling C N T) (ht : 0 < t)
    (hp : Tendsto (fun i => (distance (r i) J:ℝ)/N i) l (𝓝 t)) (k : ℕ)
    (e : ℝ) (x : P.E) (hx : x ∈ level P.heat e) :
    Advances C C (fun i => distance (r i) (J+k) - distance (r i) J)
      (T t x) (T ((2:ℝ)^k*t) (multiplier k e • x)) := by
  induction k with
  | zero =>
    simp only [Advances,Nat.add_zero,tsub_self,pow_zero,one_mul,
      multiplier,Real.one_rpow,one_smul,one_apply_eq_self,dist_self,
      tendsto_const_nhds]
  | succ k ih =>
    have hh := h _ (by positivity) _ (grid_time hp k) e _
      ((level P.heat e).smul_mem (multiplier k e) hx)
    have he : multiplier 1 e * multiplier k e = multiplier (k+1) e := by
      rw [multiplier,multiplier,multiplier,pow_one,pow_succ',
        Real.mul_rpow (by norm_num) (by positivity)]
    have hi := ih.comp hh
    rw [smul_smul,he,← mul_assoc,← pow_succ'] at hi
    have hn (i) : distance (r i) (J+k) - distance (r i) J + 2^k * distance (r i) J =
        distance (r i) (J+(k+1)) - distance (r i) J := by
      rw [distance_add,distance_add,pow_succ',mul_assoc]
      have h₀ := Nat.le_mul_of_pos_left (distance (r i) J) (show 0 < 2^k by positivity)
      omega
    simp only [hn] at hi
    exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
