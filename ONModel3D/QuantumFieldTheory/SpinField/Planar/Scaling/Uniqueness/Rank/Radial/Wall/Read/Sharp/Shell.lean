module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Inner

/-! Control the projected norm on a moving collar by the exact radial
representative at the smaller scale. Comparisons with smooth probes
use the original normalization throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Thermal.Bond (Magnetic Vector Observable D D_pos D_antitone width direction)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn Weak Retained Approximation)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u m : ℕ → ℕ} {Δ ρ K d : ℝ}
    {p : Ultrafilter ℕ} {s t : Spacing} {n : ℕ} {X : ℕ → Observable}
    {v w : Magnetic Q} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Thermal.Bond (probe read)
open Thermal.Bond.Single.Barrier.Compact (vector_smul)

def ringScale (t : Spacing) : ℝ := 4*(7*t.val/32)

theorem outside {F : Thermal.Bond.Test} (h : Cylinder (shell (ringScale t)) F) :
    Outside ((half t).val/4) F := by
  obtain ⟨A,P,hP⟩ := h
  intro ω η he
  rw [hP]
  refine congrArg P (funext fun i => ?_)
  apply he i.val.val
  intro x hx
  by_contra hh
  have hm := (i.val.property.2 (subset_tsupport _ hh)).1
  have hp : 0 < t.val := t.property
  change 4*(7*t.val/32)/4 < Critical.Interaction.radius x at hm
  change Critical.Interaction.radius x ≤ t.val/2/4 at hx
  linarith only [hm,hx,hp]

theorem collar_le (sc : Scales Q Δ) (w : Magnetic Q) (hz : Germ (ringScale t) v) :
    ⟪w,v⟫_ℝ ≤ ‖back sc (half t) w‖ * ‖v‖ := by
  let r := reciprocalScale (half t)
  have hh := Collar.move sc r hz
  have he : r.val*ringScale t = 7/4 := by
    change (t.val/2)⁻¹ * (4*(7*t.val/32)) = _
    have hp : 0 < t.val := t.property
    field_simp
    ring
  rw [he] at hh
  have ho : AEStronglyMeasurable[info exterior] (action sc r v) Q.toMeasure := by
    refine (mem_lpMeas_iff_aestronglyMeasurable.mp (Collar.mem.mpr hh)).mono (info_mono ?_)
    intro x hx
    exact (by norm_num : (1:ℝ)/4 < 7/4/4).trans hx.1
  calc
    _ = ⟪action sc r w,action sc r v⟫_ℝ := ((action sc r).inner_map_map ..).symm
    _ = ⟪back sc (half t) w,action sc r v⟫_ℝ := (Dual.left ho).symm
    _ ≤ _ := (real_inner_le_norm ..).trans_eq (by rw [LinearIsometry.norm_map])

variable {c : ℝ}

theorem collar_pair (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hw : Origin ν hS f h.pos p (half t) w)
    (hv : Weak hS f h.pos p (fun i => vector ν (X i)) v)
    (hd : ∀ᶠ i in p, ‖vector ν (signal ν t (u i)) - c • vector ν (X i)‖ ≤ d)
    {z : Magnetic Q} (hz : Germ (ringScale t) z) :
    ⟪c • v-w,z⟫_ℝ ≤ d * ‖z‖ := by
  let E := {y : Magnetic Q | ⟪c • v-w,y⟫_ℝ ≤ d * ‖y‖}
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id)
    (continuous_const.mul continuous_norm)
  suffices z ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hm : AEStronglyMeasurable[info (shell (ringScale t))] z Q.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (Collar.mem.mpr hz)
  obtain ⟨F,hF,hF'⟩ := Wall.approximate hm hε
  refine ⟨probe Q F,?_,hF'⟩
  have ht := ((hv F).const_mul c).sub (hw.pair hν (outside hF))
  have hl := (((Thermal.Bond.tendsto_read_sq ν hS f h.limit.1 F).sqrt).mono_left hk).const_mul d
  simp only [Real.sqrt_sq (norm_nonneg _)] at hl
  change ⟪c • v-w,probe Q F⟫_ℝ ≤ d * ‖probe Q F‖
  rw [inner_sub_left,real_inner_smul_left]
  refine le_of_tendsto_of_tendsto ht hl ?_
  filter_upwards [hd] with i hi
  rw [norm_sub_rev] at hi
  have ht' := (real_inner_le_norm (c • vector ν (X i) - vector ν (signal ν t (u i)))
    (Thermal.Bond.read ν hS f (reciprocal (u i) (h.pos i)) F)).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left,sample_pair hν hS f (h.pos i) (outside hF)] at ht'
  exact ht'

theorem collar_norm (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p (half t) w)
    (hv : Weak hS f h.pos p (fun i => vector ν (X i)) v)
    (hd : ∀ᶠ i in p, ‖vector ν (signal ν t (u i)) - c • vector ν (X i)‖ ≤ d)
    (hc : 0 < c) (he : 0 ≤ d) :
    ‖Collar.project (ringScale t) v‖ ≤ (‖back sc (half t) w‖+d)/c := by
  let z := Collar.project (ringScale t) v
  have hz : Germ (ringScale t) z := Collar.germ _ _
  rcases (norm_nonneg z).eq_or_lt with hn|hn
  · exact hn.ge.trans (by positivity)
  rw [le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hn
  have hb := collar_pair hν hS h hk hw hv hd hz
  rw [inner_sub_left,real_inner_smul_left,← Collar.inner hz,
    real_inner_self_eq_norm_sq] at hb
  change c * ‖z‖^2 - ⟪w,z⟫_ℝ ≤ _ at hb
  change ‖z‖ * c * ‖z‖ ≤ _
  linarith only [hb,collar_le sc w hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp
end
