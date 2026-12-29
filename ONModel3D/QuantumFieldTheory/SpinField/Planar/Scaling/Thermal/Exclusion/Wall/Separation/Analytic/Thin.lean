module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Uniform

/-! A zero reflected norm at every positive physical distance
kills a letter in any separated marked table. The wall radius may
be chosen after specifying the angular table and the location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open scoped Topology
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {X : ι → Observable}
    {p : ℕ} {C r : ℝ}

def Thin (l : Filter ι) (N : ι → ℕ) (X : ι → Observable) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → Tendsto (fun i =>
    mirror (freeState betaChi) (X i) ⌊δ*N i⌋₊) l (𝓝 0)

theorem Thin.wall (h : Thin l N X) (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hx : Widths l N p C X) (hc : 0 < C) (hr : 0 < r) :
    Tendsto (fun i => prediction (X i) ⌊r*N i⌋₊) l (𝓝 0) := by
  obtain ⟨D,hD,htr⟩ := transfers free_at_chi ht (Nat.cast_nonneg (α := ℝ) (p+1))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let c := (r/2)^(p+1)
  have hpos : 0 < c := by unfold c; positivity
  let δ := min (1/4:ℝ) (min (r/4) (ε/2*c/(D*C)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1/2 := (min_le_left ..).trans_lt (by norm_num)
  have hsmall : D*(δ*C)/c ≤ ε/2 := by
    rw [div_le_iff₀ hpos,← mul_assoc,mul_comm D,mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < D*C)).mp
      ((min_le_right ..).trans (min_le_right ..))
  have hg := (h δ hδ hδ').const_mul D
  rw [mul_zero] at hg
  have hN := (tendsto_nat_floor_mul_atTop _ hδ).comp hn
  have hq : Tendsto (fun i => (⌊r*N i⌋₊:ℝ)/N i) l (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hx δ hδ (by linarith),
    hN.eventually htr,hg.eventually_lt_const (half_pos he),
    hq.eventually_const_le (half_lt_self hr)] with i hi hu hv hw hL
  let n := ⌊r*N i⌋₊
  let w := ⌊δ*N i⌋₊
  let Z := X i
  let a := mirror (freeState betaChi) Z w
  have ha : 0 ≤ a := mirror_nonneg ..
  have hi' : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hn' : r/2 * N i ≤ (n:ℝ) := (le_div_iff₀ hi').mp hL
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn'
  have hm : (w:ℝ) ≤ δ*N i := Nat.floor_le (by positivity)
  have hw' : 2*w ≤ n := by
    have hδr : δ ≤ r/4 := (min_le_right ..).trans (min_le_left ..)
    have hle : 2*(w:ℝ) ≤ n := by
      linarith only [hm,hn',mul_le_mul_of_nonneg_right hδr hi'.le]
    exact_mod_cast hle
  have h₁ := hv n hw' Z hu.1 hu.2.1 ((n:ℝ)^(p+1)*a) (by positivity)
    (fun s hs hs' => by
      rw [Real.rpow_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs') _)
        (mirror_antitone free_at_chi (inBox_bounded _ hu.1 hu.2.1) le_rfl
          (by change 2*w ≤ s at hs; omega)) (mirror_nonneg ..) (by positivity))
  simp only [Real.rpow_natCast] at h₁
  have h₂ : (w:ℝ)^(p+1)*prediction Z w ≤ (N i:ℝ)^(p+1)*(δ*C) := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) (prediction_nonneg ..)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu.2.2 hδ.le) (pow_nonneg hi'.le (p+1)))
    unfold Z w
    exact le_of_eq (by ring)
  have h₃ : (N i:ℝ)^(p+1)*(δ*C) ≤ (n:ℝ)^(p+1)*(δ*C/c) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hn' (p+1)) (by positivity : 0 ≤ δ*C/c))
    rw [mul_pow,← show c = (r/2)^(p+1) from rfl]
    field_simp
    exact le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prediction_nonneg ..)]
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ (n:ℝ)^(p+1) by positivity)
  refine h₁.trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add (h₂.trans h₃) le_rfl) hD.le).trans_lt ?_)
  rw [← mul_add,mul_left_comm D,mul_add D,← mul_div_assoc]
  exact mul_lt_mul_of_pos_left ((add_lt_add_of_le_of_lt hsmall hw).trans_eq
    (add_halves ε)) (by positivity)

variable {m : ℕ} {W : ι → Observable} {Y : ι → Fin m → Observable} {x : ι → Fin m → Site}

theorem Thin.erase (h : Thin l N X) (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hx : Walk.Priced l N X) (hw : ∀ i, TestBound (W i) 1)
    (hy : ∀ k, Walk.Priced l N (fun i => Y i k))
    (hr : 0 < r) (hu : r ≤ 1) (hz : ∀ᶠ i in l, Walk.Clear (N i) r (W i) (x i))
    (k : Fin m) :
    Tendsto (fun i => value (W i) (x i) (Function.update (Y i) k (X i))) l (𝓝 0) := by
  obtain ⟨p,C,hc,hx⟩ := hx
  obtain ⟨M,_,hM⟩ := Walk.costs hy hr hu
  obtain ⟨D,hD,hb⟩ := exterior_bound free_at_chi ht
  have hg := ((h.wall ht hn hx hc hr).mul_const (M^(m-1))).const_mul (D^m)
  rw [zero_mul,mul_zero] at hg
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hM,hz,hx r hr hu,hn.eventually (eventually_gt_atTop 0),
    ((tendsto_nat_floor_mul_atTop _ hr).comp hn).eventually_ge_atTop 2]
    with i hi hj hk hi' hq
  obtain ⟨ha,hd⟩ := hj.move (z := x i) hr hi' (fun _ => by rw [dist_self]; positivity)
  rw [Real.norm_eq_abs]
  exact value_update hb hD (hw i) hd ha (fun _ => hq) (fun k => (hi k).1)
    (fun k => (hi k).2.1) k (fun j _ => (hi j).2.2) hk.1 hk.2.1 le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
