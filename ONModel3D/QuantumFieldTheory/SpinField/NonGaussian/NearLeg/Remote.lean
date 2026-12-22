module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Visit

/-! At a fixed scale only finitely many tip displacements are used.
The one-arm bound therefore applies simultaneously to all tips as
the ordinary endpoint escapes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Filter MeasureTheory Bridge Threshold
open Qualification (site)
open ResidencePower (Remote shell shell_le)
open Mirror (tip tip_dist)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : ℕ → Site}
    {ρ W : ℝ} {P : Site → ℝ}

theorem displaced (hν : IsFreeBoundaryState betaChi ν)
    (hb : Remote ν b) (hw : 1 < W) (x : Site) :
    ∀ᶠ n in atTop, twoPoint ν (b n-x) ≤ W * twoPoint ν (b n) := by
  filter_upwards [(hb.shift x).eventually (gt_mem_nhds hw)] with n hn
  exact (div_le_iff₀ (twoPoint_pos hν _)).mp (le_of_lt hn)

theorem tip_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Arm.IsVisit betaChi P) (hb : Remote ν b) (hw : 1 < W)
    (hk : ∀ i, P (site i) < W * width ν ρ i) (x : Site) (j : ℕ) (t : Fin 3) :
    ∀ᶠ n in atTop, twoPoint ν (b n-tip (2^j) t x) ≤ W * twoPoint ν (b n) ∧
      fourPoint ν x x (b n) (tip (2^j) t x) ≤ width ν ρ j * (W * twoPoint ν (b n)) := by
  have hu : P (x-tip (2^j) t x) < W * width ν ρ j := by
    refine lt_of_le_of_lt (hP.le_axis (v := 2^j) ?_) (hk j)
    rw [← dist_eq_norm,dist_comm,tip_dist]
  filter_upwards [displaced hν hb hw (tip (2^j) t x),
    (hb.visit hν hP (tip (2^j) t x) x).eventually (gt_mem_nhds hu)] with n hn he
  refine ⟨hn,?_⟩
  rw [fourPoint_comm_right,mul_left_comm,← mul_assoc]
  exact (div_le_iff₀ (twoPoint_pos hν _)).mp (le_of_lt he)

theorem shell_input (hν : IsFreeBoundaryState betaChi ν)
    (hP : Arm.IsVisit betaChi P) (hb : Remote ν b) (hw : 1 < W)
    (hk : ∀ i, P (site i) < W * width ν ρ i) (B i : ℕ) :
    ∀ᶠ n in atTop, Input ν ρ i (b n) (shell B (2^i)) (W * twoPoint ν (b n)) := by
  have far (x : Site) : ∀ᶠ n in atTop, (2:ℝ)^i ≤ dist (b n) x := by
    have hi : Function.Injective (fun y : Site => y-x) := fun _ _ h => sub_left_inj.mp h
    have ht := Separation.escaping.comp (hi.tendsto_cofinite.comp hb.escape)
    filter_upwards [ht.eventually (eventually_ge_atTop (2^i))] with n hn
    rw [dist_eq_norm,← cast_radius]
    exact_mod_cast (show 2^i ≤ Charge.Tail.radius (b n-x) from hn)
  let S := shell B (2^i)
  have ht := (eventually_all_finset S).mpr fun x _ =>
    (eventually_all_finset (Finset.range (i+1))).mpr fun j _ =>
      eventually_all.mpr fun t => tip_bounds hν hP hb hw hk x j t
  filter_upwards [ht,far 0,(eventually_all_finset S).mpr fun x _ =>
    (displaced hν hb hw x).and (far x)] with n hn h0 he
  have hj (j : ℕ) (hl : 64*2^j ≤ 2^i) : j ∈ Finset.range (i+1) := by
    rw [Finset.mem_range,Nat.lt_succ_iff]
    exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).le_iff_le.mp (by omega)
  have hp := twoPoint_pos hν (b n)
  refine ⟨mul_nonneg (by linarith) hp.le,?_,le_mul_of_one_le_left hp.le hw.le,
    fun x hx => (he x hx).1,?_,?_,fun j hl x hx t => (hn x hx j (hj j hl) t).1,
    fun j hl x hx t => (hn x hx j (hj j hl) t).2⟩
  · exact (dist_pos.mp (lt_of_lt_of_le (by positivity) h0)).symm
  · intro x hx
    rw [dist_zero_left]
    have hy : (2:ℝ)^i ≤ |(x 0:ℝ)| := by
      rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact_mod_cast (shell_le hx)
    linarith only [hy,abs_coord x 0,norm_nonneg x]
  · intro x hx
    linarith only [(he x hx).2,dist_nonneg (x := b n) (y := x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
