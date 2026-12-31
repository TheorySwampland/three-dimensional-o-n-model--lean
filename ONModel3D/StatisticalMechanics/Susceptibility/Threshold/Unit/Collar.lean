module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Sharp

/-! The shell seen at its own radial scale lies in the exterior.
Testing its projection against smooth probes charges the clipping
error only once, with no loss in the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Bond (Magnetic Observable probe width)
open Bond.Single
open Bond.Single.Barrier.Compact (Weak)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Wall.Read (back)
open Wall.Read.Sharp (half)
open Wall.Read.Word.Variable (Origin)
open Wall.Read.Word.Variable.Sharp (signal sample_pair)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {X G : ℕ → Observable} {p : Ultrafilter ℕ}
    {Δ c d : ℝ} {s b : Spacing} {v w : Magnetic Q}

theorem shell_outside {F : Bond.Test} (h : Cylinder (shell s.val) F) :
    Outside (s.val/4) F := by
  obtain ⟨A,P,hP⟩ := h
  intro ω η he
  rw [hP]
  refine congrArg P (funext fun i => ?_)
  apply he i.val.val
  intro x hx
  by_contra hh
  exact hx.not_gt (i.val.property.2 (subset_tsupport _ hh)).1

theorem collar_le (sc : Scales Q Δ) (w : Magnetic Q) (hz : Germ s.val v) :
    ⟪w,v⟫_ℝ ≤ ‖back sc s w‖ * ‖v‖ := by
  let r := reciprocalScale s
  have hh := Collar.move sc r hz
  have he : r.val*s.val = 1 := inv_mul_cancel₀ s.property.ne'
  rw [he] at hh
  calc
    _ = ⟪action sc r w,action sc r v⟫_ℝ := ((action sc r).inner_map_map ..).symm
    _ = ⟪back sc s w,action sc r v⟫_ℝ := (Wall.Dual.left (Wall.exterior_prediction hh)).symm
    _ ≤ _ := (real_inner_le_norm ..).trans_eq (by rw [LinearIsometry.norm_map])

theorem collar_pair (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hw : Origin ν hS f h.pos p s X w) (hb : b.val/2 ≤ s.val)
    (hv : Weak hS f h.pos p (fun i => vector ν (G i)) v)
    (hd : ∀ᶠ i in p, ‖vector ν (signal ν b (u i) (X i)) - c • vector ν (G i)‖ ≤ d)
    {z : Magnetic Q} (hz : Germ s.val z) :
    ⟪c • v-w,z⟫_ℝ ≤ d * ‖z‖ := by
  let E := {y : Magnetic Q | ⟪c • v-w,y⟫_ℝ ≤ d * ‖y‖}
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id)
    (continuous_const.mul continuous_norm)
  suffices z ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hm : AEStronglyMeasurable[info (shell s.val)] z Q.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (Collar.mem.mpr hz)
  obtain ⟨F,hF,hF'⟩ := Wall.approximate hm hε
  refine ⟨probe Q F,?_,hF'⟩
  have ho := shell_outside hF
  have ho' : Outside ((half b).val/4) F :=
    Outer.outside (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 4)) ho
  have ht := ((hv F).const_mul c).sub (hw.pair hν ho)
  have hl := (((Bond.tendsto_read_sq ν hS f h.limit.1 F).sqrt).mono_left hk).const_mul d
  simp only [Real.sqrt_sq (norm_nonneg _)] at hl
  change ⟪c • v-w,probe Q F⟫_ℝ ≤ d * ‖probe Q F‖
  rw [inner_sub_left,real_inner_smul_left]
  refine le_of_tendsto_of_tendsto ht hl ?_
  filter_upwards [hd] with i hi
  rw [norm_sub_rev] at hi
  have ht' := (real_inner_le_norm (c • vector ν (G i) - vector ν (signal ν b (u i) (X i)))
    (Bond.read ν hS f (reciprocal (u i) (h.pos i)) F)).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left,sample_pair hν hS f (h.pos i) ho'] at ht'
  exact ht'

theorem collar_norm (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p s X w) (hb : b.val/2 ≤ s.val)
    (hv : Weak hS f h.pos p (fun i => vector ν (G i)) v)
    (hd : ∀ᶠ i in p, ‖vector ν (signal ν b (u i) (X i)) - c • vector ν (G i)‖ ≤ d)
    (hc : 0 < c) (he : 0 ≤ d) :
    ‖Collar.project s.val v‖ ≤ (‖back sc s w‖+d)/c := by
  let z := Collar.project s.val v
  have hz : Germ s.val z := Collar.germ _ _
  rcases (norm_nonneg z).eq_or_lt with hn|hn
  · exact hn.ge.trans (by positivity)
  rw [le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hn
  have hb' := collar_pair hν hS h hk hw hb hv hd hz
  rw [inner_sub_left,real_inner_smul_left,← Collar.inner hz,
    real_inner_self_eq_norm_sq] at hb'
  change c * ‖z‖^2 - ⟪w,z⟫_ℝ ≤ _ at hb'
  change ‖z‖ * c * ‖z‖ ≤ _
  linarith only [hb',collar_le sc w hz]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
