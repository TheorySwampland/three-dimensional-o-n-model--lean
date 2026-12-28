module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read

/-! Homogeneity of the separated kernels gives an exact transport
identity for the product of the probe gain and the axial reading.
No conditions are imposed on coincident insertions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Equator.Magnetic (kernel)
open Equator.Rigid (line)
open Equator.Orbit (gain act)
open Harmonic.Pair (axisPoint axis_ne)
open scoped Topology

def Homogeneous (Q : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    ∀ r : Spacing, kernel Q n l (r.val • x) = r.val ^ (-(n : ℝ) * Δ) * kernel Q n l x

namespace Homogeneous

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {M : MomentFamily 2} {K : Kernel 2} {c : Spacing}

theorem of_conformal (hm : RepresentsMoments (Q.map (fun ω => c.val • ω)) M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) : Homogeneous Q Δ := by
  have he {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
      kernel Q n l x = K n l x / c.val ^ n := by
    have ht := (FirstZero.Ball.word_limit hm hk l hx
      Rotation.radius_tendsto (Rotation.probes_bump x)).div_const (c.val ^ n)
    simp only [kernel, ite_eq_left hx]
    refine Tendsto.limUnder_eq (ht.congr fun i => ?_)
    rw [FirstZero.Ball.RealWord,mixedMoment_map_smul,
      mul_div_cancel_left₀ _ (pow_pos c.property _).ne']
    rfl
  intro n l x hx r
  have hi : Function.Injective (r.val • x) := fun _ _ e =>
    hx (smul_right_injective _ r.property.ne' e)
  have ht := (hc n l x hx).1 1 0 r.val (by simp) r.property
  simp only [Matrix.one_mulVec, add_zero] at ht
  rw [he l hi,he l hx,← mul_div_assoc]
  exact congrArg (fun y => y / c.val ^ n) ht

theorem axis (h : Homogeneous Q Δ) {r : ℝ} (hr : 0 < r) :
    line Q r = r ^ (-2 * Δ) * line Q 1 := by
  let x : Config 2 2 := ![axisPoint 1,0]
  have hi : Function.Injective x := Matrix.injective_pair_iff_ne.mpr (axis_ne one_pos)
  have he : r • x = ![axisPoint r,0] := by
    funext i
    fin_cases i
    · funext j
      by_cases hj : j = 0 <;> simp [x,axisPoint,hj]
    simp [x]
  have ht := h 2 ![0,0] x hi ⟨r,hr⟩
  simp only [Nat.cast_ofNat,he] at ht
  exact ht

theorem step (h : Homogeneous Q Δ) (hd : Δ < 1) (hp : 0 < line Q 1) :
    line Q 1 < 4 * line Q 2 := by
  have ht : (1:ℝ) / 4 < 2 ^ (-2*Δ) := by
    rw [show (1:ℝ)/4 = 2 ^ (-(2:ℝ)) by rw [Real.rpow_neg zero_le_two,Real.rpow_two]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [hd])
  rw [h.axis two_pos,← mul_assoc]
  exact lt_mul_of_one_lt_left hp (by linarith only [ht])

theorem gain_axis (h : Homogeneous Q Δ) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (r : Spacing) :
    gain f r Q ^ 2 * line (act f r Q) 1 = r.val ^ (2 * Δ) * line Q 1 := by
  have he := Equator.Rigid.line_timeAct hν hS hf hQ (-Real.log r.val) one_pos
  have hs : Selection.Speed.spacing (-Real.log r.val) = r :=
    Subtype.ext (by simp [Selection.Speed.spacing,Real.exp_log r.property])
  rw [Equator.Orbit.timeAct,hs,mul_one,Real.exp_neg,Real.exp_log r.property,
    h.axis (inv_pos.mpr r.property),Real.inv_rpow r.property.le,← Real.rpow_neg r.property.le,
    neg_mul,neg_neg] at he
  exact he.symm

end Homogeneous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
