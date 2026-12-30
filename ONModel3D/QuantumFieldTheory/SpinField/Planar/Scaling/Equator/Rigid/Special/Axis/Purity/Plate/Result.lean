module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every vector of the physical frame is approximated by the wave of one
bounded observable in a cube, seen from the plane that touches the cube.
The plane at twice the distance sees the same vector after physical heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate

open Filter MeasureTheory StatisticalMechanics NonGaussian
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le toWhole family localNet origin count)
open Equator.Plane.Bridge (Config)
open Selection.Threshold (Fiber)
open Stress.Fixed (IsBoundedObservable)
open Thermal.Exclusion.Detection.Mixing (transition_bound Advances)
open Thermal.Exclusion.Delete.Exterior.Motion (Pair change_time)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped Topology

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) ht}
    (hj : Realizes (Reality.plane hν (nested_le U hW) ht) P j)
    {N : ℕ → ℕ} (hN : Tendsto (fun i => (N i:ℝ) / Real.exp (t i)) U (𝓝 1))

include hN ht in
theorem scale_atTop : Tendsto N U atTop := by
  have he := Real.tendsto_exp_atTop.comp ht
  refine tendsto_natCast_atTop_iff.mp ((he.atTop_mul_pos zero_lt_one hN).congr fun i => ?_)
  exact mul_div_cancel₀ _ (Real.exp_pos (t i)).ne'

include hN in
/-- A slab of half the height and width s lies in the cube of radius s N. -/
theorem size_fit {s : ℝ} (hs : 0 < s) : ∀ᶠ i in U, size t (s/2) i ≤ ⌊s*N i⌋₊ := by
  filter_upwards [hN.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)] with i hi
  refine Nat.floor_mono ?_
  have h := (lt_div_iff₀ (Real.exp_pos (t i))).mp hi
  have := mul_le_mul_of_nonneg_left h.le hs.le
  linarith only [this]

include hN in
/-- Twice the number of steps for the time s is s N up to a vanishing part. -/
theorem count_ratio {s : ℝ} (hs : 0 < s) (ht : Tendsto t U atTop) :
    Tendsto (fun i => ((2 * count t s i : ℕ):ℝ) / N i) U (𝓝 s) := by
  have he := Real.tendsto_exp_atTop.comp ht
  have h₁ : Tendsto (fun i => ((count t s i:ℕ):ℝ) / (Real.exp (t i) / 2)) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop (R := ℝ) hs.le).comp (he.atTop_div_const zero_lt_two)).congr
      fun i => by simp only [Function.comp_apply,count,Energy.ticks,mul_comm s]
  have h := h₁.div hN one_ne_zero
  rw [div_one] at h
  refine h.congr fun i => ?_
  have hE := (Real.exp_pos (t i)).ne'
  change (count t s i:ℝ) / (Real.exp (t i) / 2) / ((N i:ℝ) / Real.exp (t i)) = _
  push_cast
  field_simp

include hN in
/-- One bounded observable in the cube of radius s N reads a vector of the
frame from the touching plane and its heat evolution from the double height. -/
theorem frame_pair
    (hc : ∀ D, IsOpen D → D.Nonempty →
      Cyclic (localNet hν (nested_le U hW) ht D) (origin hν (nested_le U hW) ht))
    {s : ℝ} (hs : 0 < s) {z w : P.E}
    (hw : j w = Plane.time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) (j z)) :
    Pair (frame hν hW ht hj) (fun i => ⌊s*N i⌋₊) z w := by
  intro ε hε
  have hNt := scale_atTop ht hN
  have hadv : Advances (frame hν hW ht hj) (frame hν hW ht hj) (fun i => ⌊s*N i⌋₊) z w :=
    change_time (frame_heat hν hW ht hj hs hw) hNt hs (count_ratio hN hs ht)
      (Thermal.Exclusion.Delete.Exterior.radius_limit hNt hs)
  obtain ⟨x,⟨ξ,hξ,hx⟩,hd⟩ := slab_dense (hW := hW) hc (half_pos hs) (half_pos hs) (j z)
    (show 0 < ε/4 by positivity)
  have hnear : ∀ᶠ i in U, dist (carry hν (ξ.val i)) ((frame hν hW ht hj).lift i z) < ε/4 := by
    let η := ξ - chosen ht (toWhole hν hW ht (j z))
    have hv : Ultra.vector U η = toWhole hν hW ht (x - j z) := by
      rw [map_sub,← hξ]
      exact (LinearMap.map_sub (Ultra.vector U (E := family ν)) ξ _).trans
        (congrArg (Ultra.vector U ξ - ·) (chosen_spec ht _))
    have hn := Ultra.norm_vector U η
    rw [hv,LinearIsometry.norm_map,← dist_eq_norm,dist_comm] at hn
    filter_upwards [hn.eventually_lt_const hd] with i hi
    rw [frame_lift,reading,dist_eq_norm,← map_sub]
    exact (carry_le hν _).trans_lt hi
  filter_upwards [hx,size_fit hN hs,hnear,
    (Metric.tendsto_nhds.mp hadv) (ε/4) (by positivity)] with i hi hp hq ha
  obtain ⟨X,hX,hb,he⟩ := hi.borel hν (p := ⌊s*N i⌋₊) (hp.trans (by omega)) hp
  refine ⟨X,hX,hb,?_⟩
  have hl : DependsOn X (Stiffness.Markov.lower 2 (⌊s*N i⌋₊:ℤ)) :=
    hb.mono fun _ hy => (Stress.Fixed.Construction.Displacement.coord_le hy 2).2
  rw [Thermal.Exclusion.Detection.Mixing.borel_pow hX hl,he]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at ha
  have h₂ := (Thermal.Exclusion.Detection.Positive.heat_le transition_bound
    (carry hν (ξ.val i)) ((frame hν hW ht hj).lift i z) ⌊s*N i⌋₊).trans_lt hq
  have h₃ := dist_triangle ((Thermal.Exclusion.Detection.Mixing.transition ^ ⌊s*N i⌋₊)
    (carry hν (ξ.val i))) ((Thermal.Exclusion.Detection.Mixing.transition ^ ⌊s*N i⌋₊)
    ((frame hν hW ht hj).lift i z)) ((frame hν hW ht hj).lift i w)
  linarith only [hε,hq,ha,h₂,h₃]

include hN in
/-- The frame has the two readings of every energy mode, once the terminal
map doubles its time by physical heat. -/
theorem frame_plates [CompleteSpace P.E] {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    (hc : ∀ D, IsOpen D → D.Nonempty →
      Cyclic (localNet hν (nested_le U hW) ht D) (origin hν (nested_le U hW) ht))
    (hS : ∀ s > (0:ℝ), ∀ e, ∀ x ∈ Selection.Threshold.level P.heat e,
      j (S.terminal (2*s) (Thermal.Exclusion.Detection.Mixing.multiplier 1 e • x)) =
        Plane.time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) (j (S.terminal s x))) :
    Thermal.Exclusion.Delete.Exterior.Motion.Plates (frame hν hW ht hj) S N :=
  fun _ hs e x hx => frame_pair hν hW ht hj hN hc hs (hS _ hs e x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate
end
