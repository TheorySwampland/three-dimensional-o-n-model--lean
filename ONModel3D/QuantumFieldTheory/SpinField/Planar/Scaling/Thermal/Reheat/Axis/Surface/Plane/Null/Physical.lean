module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Rescale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Grid.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Physical

/-! Construct the full physical spectral tube from shifted heat coefficients on thermal grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null

section

open Complex StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Rigid.Special.Axis.MagneticNet.Null
  (Triple tube scaled_room meshPoint normal scale_inner unscale)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (across)
open scoped InnerProductSpace

variable {p η R : ℝ}

theorem rescale_full (β : Band)
    (h : Speed.Full β p η) (hR : 0 < R) (x y : Whole β) :
    ∃ f : Triple → ℂ, DifferentiableOn ℂ f (tube p) ∧
      (∀ z ∈ tube p, ‖f z‖ ≤ ‖x‖*‖y‖) ∧
      ∀ v : Site, 0 ≤ v 0 → ‖f (meshPoint R v) - ⟪x,Cone.spatial β (across 0 v) (by simp)
        ((forward β ^ (v 0).toNat) y)⟫_ℂ‖ ≤ ‖x‖*‖y‖ * Real.exp (-(v 0:ℝ)*η) := by
  obtain ⟨F,hF,he⟩ := h _ _ (normal x) (normal y)
  let c : ℂ := ↑(‖x‖*‖y‖)
  have hc : ‖c‖ = ‖x‖*‖y‖ := by
    rw [show c = ((‖x‖*‖y‖:ℝ):ℂ) from rfl,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine ⟨fun z => c * F ((R:ℂ)*z.1,(R:ℂ)*z.2.1,(R:ℂ)*z.2.2),?_,?_,?_⟩
  · exact (differentiable_const c |>.mul (hF.entire.comp (by fun_prop))).differentiableOn
  · intro z hz
    rw [norm_mul,hc]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hF.bound _ _ _ (scaled_room hz hR))
  · intro v hv
    simp only [meshPoint,unscale hR]
    let A := Cone.spatial β (across 0 v) (by simp) * (forward β ^ (v 0).toNat)
    change ‖c * F _ - ⟪x,A y⟫_ℂ‖ ≤ _
    have hs : c * ⟪NormedSpace.normalize x,A (NormedSpace.normalize y)⟫_ℂ = ⟪x,A y⟫_ℂ :=
      scale_inner x y A
    rw [← hs,← mul_sub,norm_mul,hc]
    exact mul_le_mul_of_nonneg_left (he v hv) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Loop.Time.Light.Plane (count nested_le)
open Equator.Loop.Time.Light.Ultra (act act_apply inner_vector operator operator_vector sections vector)
open Equator.Rigid.Special.Axis.MagneticNet.Null (node node_across node_time)
open Recovery.Plane.Cone.Position (offset)
open Cone
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (across)
open scoped Topology InnerProductSpace

variable {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {s : ℝ}

theorem node_pair_limit (b : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    (X Y : sections (family b)) (x y : Hilbert b (nested_le U hW) ht)
    (hx : vector U X = toWhole b hW ht x) (hy : vector U Y = toWhole b hW ht y)
    (hs : 0 < s) (a : ℝ) :
    Tendsto (fun n => ⟪X.val n, Cone.spatial (b n) (across 0 (node t s a n)) (by simp)
      ((forward (b n) ^ (node t s a n 0).toNat) (Y.val n))⟫_ℂ) U
      (𝓝 ⟪x, Physical.shift b hW ht ((a : ℂ) * Complex.I)
        (time b (nested_le U hW) ht ((s : ℂ) * Complex.I) y)⟫_ℂ) := by
  let heatRows := wholePower b (count t s)
  let Z := Position.ride b (offset t ((a : ℂ) * Complex.I)) (act heatRows Y)
  have hZ :
      vector U Z = toWhole b hW ht (Physical.shift b hW ht ((a : ℂ) * Complex.I)
        (time b (nested_le U hW) ht ((s : ℂ) * Complex.I) y)) := by
    rw [Physical.embed_shift, Physical.embed_heat b hW ht hs, ← hy]
    change vector U Z = Position.motion b U (offset t ((a : ℂ) * Complex.I))
      (operator U heatRows (vector U Y))
    rw [operator_vector, Position.motion_vector]
  have h := inner_vector U X Z
  rw [hx, hZ, (toWhole b hW ht).inner_map_map] at h
  refine h.congr fun n => ?_
  dsimp only [Z]
  simp only [Position.ride_apply, act_apply, node_across, node_time, Int.toNat_natCast]
  change ⟪X.val n, Position.transport (b n) (offset t ((a : ℂ) * Complex.I) n)
    ((step (b n) ^ count t s n) (Y.val n))⟫_ℂ = _
  simp only [pow_mul, pow_two, step, Position.transport]

end

section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Light.Ultra (sections vector vector_surjective norm_vector)
open Equator.Rigid.Special.Axis.MagneticNet.Null
  (Triple tube tube_limit node_limit decay real_point node_time_nonneg)
open Cone.Physical (shift)
open Recovery.Plane.Cone.Ray (count_limit)
open scoped Topology InnerProductSpace

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {p : ℝ}
variable (b : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

private theorem narrow (x y : Hilbert b (nested_le U hW) ht) (hp : 1 < p) :
    ∃ f : Triple → ℂ, DifferentiableOn ℂ f (tube p) ∧
      (∀ z ∈ tube p, ‖f z‖ ≤ ‖x‖*‖y‖) ∧ ∀ s > (0:ℝ), ∀ a : ℝ,
      f ((s:ℂ),(a:ℂ),0) = ⟪x,shift b hW ht ((a:ℂ)*Complex.I)
        (time b (nested_le U hW) ht ((s:ℂ)*Complex.I) y)⟫_ℂ := by
  have hsurj := vector_surjective (E := family b) U (count_limit ht zero_lt_one)
  obtain ⟨X,hX⟩ := hsurj (toWhole b hW ht x)
  obtain ⟨Y,hY⟩ := hsurj (toWhole b hW ht y)
  obtain ⟨d,hd,h⟩ := Speed.full hp
  choose F hF hb he using fun n =>
    rescale_full (b n) (h (b n)) (Real.exp_pos (t n)) (X.val n) (Y.val n)
  have hn := (norm_vector U X).mul (norm_vector U Y)
  rw [hX,hY,LinearIsometry.norm_map,LinearIsometry.norm_map] at hn
  obtain ⟨f,hf,hb',hl⟩ := tube_limit (p := fun _ => p) tendsto_const_nhds hn hF hb
  refine ⟨f,hf,hb',?_⟩
  intro s hs a
  have hm := hl _ (real_point p hs a) _ (node_limit ht hs a)
  have hv := node_pair_limit b hW ht X Y x y hX hY hs a
  have h₀ := hn.mul (decay ht hs a hd)
  rw [mul_zero] at h₀
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto (hm.sub hv).norm h₀
    (.of_forall fun n => he n _ (node_time_nonneg t s a n))) (norm_nonneg _)

theorem physical_tube (x y : Hilbert b (nested_le U hW) ht) :
    ∃ f : Triple → ℂ, DifferentiableOn ℂ f (tube 1) ∧
      (∀ z ∈ tube 1, ‖f z‖ ≤ ‖x‖*‖y‖) ∧ ∀ s > (0:ℝ), ∀ a : ℝ,
      f ((s:ℂ),(a:ℂ),0) = ⟪x,shift b hW ht ((a:ℂ)*Complex.I)
        (time b (nested_le U hW) ht ((s:ℂ)*Complex.I) y)⟫_ℂ := by
  let aperture (n : ℕ) := 1 + Real.exp (-(t n))
  have hp (n) : 1 < aperture n := lt_add_of_pos_right _ (Real.exp_pos _)
  have hu : Tendsto aperture U (𝓝 1) := by
    simpa only [aperture,Function.comp_def,add_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_add 1
  choose F hF hb he using fun n => narrow b hW ht x y (hp n)
  obtain ⟨f,hf,hb',hl⟩ := tube_limit hu (B := fun _ => ‖x‖*‖y‖) tendsto_const_nhds hF hb
  refine ⟨f,hf,hb',?_⟩
  intro s hs a
  exact tendsto_nhds_unique (hl _ (real_point 1 hs a) _ tendsto_const_nhds)
    (tendsto_const_nhds.congr fun i => (he i s hs a).symm)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null
end
