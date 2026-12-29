module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Truncate

/-! The local contact factor disappears when the mesh is refined, even
if it is unbounded as a function of the translated center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse
open Potential (opening)

variable {S : Finset Sweep.Site → ℝ} {M β t z θ : ℝ}

private theorem geometric (N m : ℕ) :
    (∑ i ∈ Finset.range m, (1/2:ℝ)^i * (N+i)) +
      2*(1/2:ℝ)^m * ((N:ℝ)+m+1) = 2*((N:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,pow_succ,Nat.cast_succ]
    linarith only [ih]

theorem cost (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (z : ℝ) (hz : exp z ≤ 1/2000000) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t R : ℝ, 0 ≤ R →
      (∀ i : ℕ, (∫ s in Potential.band k, slope S (opening z i/2) (t+s)) ≤
        R * ((N:ℝ)+i)) →
      ∀ β ∈ Ioc (0:ℝ) (1/1000000),
        (∫ s in Potential.band k, smallCharge S β (t+s)) ≤ C * R * N := by
  refine ⟨4,by norm_num,?_⟩
  intro N hN t R hR hb β hβ
  let B := ∫ s in Potential.band k, slope S 0 (t+s)
  have ht : Tendsto (fun m : ℕ => 4*R*N + (1/2:ℝ)^m * B) atTop (𝓝 (4*R*N)) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const B |>.const_add (4*R*N)
  apply ge_of_tendsto ht
  refine .of_forall fun m => ?_
  have hi (i : ℕ) : IntegrableOn (fun s => (1/2:ℝ)^i * slope S (opening z i/2) (t+s))
      (Potential.band k) :=
    (slope_integrable hs (half_pos (show 0 < opening z i from exp_pos _)).le t k).const_mul _
  have hj := (slope_integrable hs le_rfl t k).const_mul ((1/2:ℝ)^m)
  have hx := integral_mono_ae (integrable hs hβ t k)
    ((integrable_finsetSum (Finset.range m) (fun i _ => hi i)).add hj)
    (.of_forall fun s => truncate hs hf hz hβ m (t+s))
  rw [integral_add' (integrable_finsetSum _ (fun i _ => hi i)) hj,
    integral_finsetSum _ (fun i _ => hi i),integral_const_mul] at hx
  refine hx.trans (add_le_add ?_ le_rfl)
  refine le_trans (b := ∑ i ∈ Finset.range m, (1/2:ℝ)^i * (R * ((N:ℝ)+i)))
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (by positivity)
  simp_rw [mul_left_comm ((1/2:ℝ)^_) R]
  rw [← Finset.mul_sum]
  have hp : 0 ≤ 2*(1/2:ℝ)^m * ((N:ℝ)+m+1) := by positivity
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu := (le_add_of_nonneg_right hp).trans_eq (geometric N m)
  linarith only [mul_le_mul_of_nonneg_left hu hR,mul_le_mul_of_nonneg_left hN' hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head
end
