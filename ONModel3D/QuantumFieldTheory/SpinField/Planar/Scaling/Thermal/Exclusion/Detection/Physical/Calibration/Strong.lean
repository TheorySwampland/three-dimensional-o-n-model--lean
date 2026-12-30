module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reduction

/-! An identity on the ambient layer Hilbert space passes first
to the original complex planes and then to their real readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested nested_le toWhole family realize)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity (wholes)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W

variable {P : Fiber} {F : Frame P (U : Filter ℕ)} {j : P.E → Hilbert hν (nested_le U hW) ht}
    {X : Ultra.operators Wave.Layer} {x y : P.E} {v : ℕ → State}

theorem genuine_vector {a b : H} (he : Ultra.operator V X (J a) = J b) :
    Ultra.operator U (Edge.genuine ν W X) (toWhole hν hW ht a) = toWhole hν hW ht b := by
  refine ext_inner_left ℂ fun z => ?_
  rw [← Plane.genuine_pullback hν hW X,Recover.pullback_inner,Plane.embed_toWhole,he,
    ← Plane.embed_toWhole hν hW ht b,LinearIsometry.inner_map_map]

theorem Coordinates.of_section (c : Coordinates (P := P) hν hW ht F j)
    {s : Ultra.sections (family ν)} {w : H} (hs : Ultra.vector U s = toWhole hν hW ht w)
    (hy : j y = (1/2 : ℂ) • (w + (Θ).act w)) :
    Realizes F (fun i => row hν (s.val i)) y := by
  let b := (1/2 : ℂ) • (s + rows (wholes ν) s)
  refine (c.realizes (s := b) (fun i => upright_row hν _)).mpr ?_
  unfold b
  rw [map_smul,map_add,← limit_vector,hs,
    ← Equator.Rigid.Special.Axis.Purity.toWhole_real,hy,map_smul,map_add]

theorem Coordinates.reduces (c : Coordinates (P := P) hν hW ht F j)
    {w : H} (he : Ultra.operator V X (J (j x)) = J w)
    (hy : j y = (1/2 : ℂ) • (w + (Θ).act w)) (hv : Realizes F v x) :
    Realizes F (fun i => reduction hν W X i (v i)) y := by
  let s := realRows hν hW ht (j x)
  let b := Ultra.act (Edge.genuine ν W X) s
  have h₁ : Ultra.vector U b = toWhole hν hW ht w := by
    change Ultra.vector U (Ultra.act _ s) = _
    rw [← Ultra.operator_vector,show Ultra.vector U s = _ from realRows_vector hν hW ht (c.fixed x)]
    exact genuine_vector he
  have h₂ := c.of_section h₁ hy
  obtain ⟨K,hK⟩ := X.property
  have h₃ := (Tendsto.const_mul K hv).add h₂
  rw [mul_zero,zero_add] at h₃
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h₃
  refine (dist_triangle _ (Positive.Cross.Plane.embed (row hν (b.val i))) _).trans
    (add_le_add ?_ le_rfl)
  rw [LinearIsometry.dist_map,← c.distance x i (v i)]
  let T := Edge.rowWeak ν W i X
  change dist (row hν (T (upright hν (v i)))) (row hν (T (s.val i))) ≤ _
  rw [dist_eq_norm,← map_sub,← map_sub]
  refine ((row hν).le_of_opNorm_le (row_norm hν) _).trans ?_
  rw [one_mul,dist_eq_norm]
  exact T.le_of_opNorm_le (Edge.genuine_bound ν W X hK i) _

theorem Coordinates.applies (c : Coordinates (P := P) hν hW ht F j)
    (he : Ultra.operator V X (J (j x)) = J (j y)) (hv : Realizes F v x) :
    Realizes F (fun i => reduction hν W X i (v i)) y := by
  refine c.reduces he ?_ hv
  rw [c.fixed]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
