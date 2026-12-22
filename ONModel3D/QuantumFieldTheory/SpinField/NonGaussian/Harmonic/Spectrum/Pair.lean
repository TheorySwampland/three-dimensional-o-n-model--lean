module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Decay

/-! A point at depth d/2 realizes the pair with a delay d. The square root of two compensates for taking just the real coordinate of the complex harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Half (Side axis gram coefficient path)
open Cluster (positiveLabel)

def place (t : ℝ) (y : Plane) := t • Critical.Rotation.axis 0 + coordinatePacketTransverse 0 y

theorem place_time (t : ℝ) (y : Plane) : place t y 0 = t := by
  simp [place,Critical.Rotation.axis]

def atom (b : Mode) (hd : 0 < d) : Side (axis 0) where
  n := 1
  label _ := positiveLabel b
  color _ := 0
  pos _ := (d/2) • Critical.Rotation.axis 0
  injective := fun _ _ _ => Subsingleton.elim _ _
  positive _ := by
    change 0 < ((d/2) • Critical.Rotation.axis 0) 0
    simp [Critical.Rotation.axis,hd]

def state (b : Mode) (hd : 0 < d) : Side (axis 0) →₀ ℂ :=
  Finsupp.single (atom b hd) (Real.sqrt 2 : ℂ)

variable [f.NeBot] (h : Limit.Joint ν η f v)

include h in
theorem real_entry (b : Mode) (hd : 0 < d) (ht : 0 ≤ t) (y : Plane) :
    2 * Half.entry ν f v (atom b hd) (Half.shift (atom b hd) (path 0 t y)) =
      (profile ν f v b (-place (d+t) y) : ℂ) := by
  let X := (d/2) • Critical.Rotation.axis 0
  let Y := X + place t y
  let W := -(X : Point 2)
  have hw : (coordinateFieldMirror 0).reflect X = W := by
    rw [show X = (d/2) • Critical.Rotation.axis 0 from rfl,map_smul,
      (Critical.Rotation.axis_forward 0).reflected,smul_neg]
  have hx : W-Y = -place (d+t) y := by
    change -((d/2) • Critical.Rotation.axis 0) - ((d/2) • Critical.Rotation.axis 0 +
      place t y) = _
    unfold place
    module
  have hu : W ≠ Y := sub_ne_zero.mp (by
    rw [hx]
    apply neg_ne_zero.mpr
    intro he
    have he' := congrFun he 0
    rw [place_time,Pi.zero_apply] at he'
    linarith)
  have hp : Half.combine (atom b hd) (Half.shift (atom b hd) (path 0 t y)) = ![W,Y] := by
    funext j
    change Fin ((1:ℕ)+1) at j
    refine Fin.addCases (m := 1) (n := 1) (fun r => ?_) (fun r => ?_) j
    · obtain rfl := Subsingleton.elim r 0
      exact hw
    obtain rfl := Subsingleton.elim r 0
    change X + (path 0 t y).val = Y
    rw [Half.path_val 0 ht]
    rfl
  rw [Half.entry,hp,← hx]
  have he := Cluster.two_value h b hu
  have hq : Fin.append (atom b hd).label (atom b hd).label =
      ![positiveLabel b,positiveLabel b] := by funext j; fin_cases j <;> rfl
  have hb : Fin.append (atom b hd).color (atom b hd).color = ![0,0] := by
    funext j; fin_cases j <;> rfl
  have hc : 2 * (Cartesian.limit ν f v ![positiveLabel b,positiveLabel b] ![0,0] ![W,Y] : ℂ) =
      (profile ν f v b (W-Y) : ℂ) := by exact_mod_cast he
  rw [← hq,← hb] at hc
  exact hc

theorem coefficient_eq (b : Mode) (hd : 0 < d) (ht : 0 ≤ t) (y : Plane) :
    coefficient h (Half.polynomial h 0 (state b hd)) t y =
      (profile ν f v b (-place (d+t) y) : ℂ) := by
  rw [state,Half.polynomial,Finsupp.linearCombination_single,coefficient,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.ofReal_ofNat,
    Half.orbit,Half.translate_vector,(gram h (axis 0)).inner_vector]
  exact real_entry h b hd ht y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
