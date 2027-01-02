module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Parity

/-! Under central inversion the free index of the constant velocity test is odd. The additional position index in the linear test makes the torque even. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter
open Stress (Tensor magneticExtension radialCut)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective frame_good size_frame)
open Stress.WardFlux (radialFactor gate gate_smooth)
open Stress.WardFlux.Single (bell Captures interior_bell)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open StressTensor.Unitarity (Angular)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {B : Tensor} {n : ℕ} {a b : Fin 3}
    {x y : Point 2} {z : Config 2 n}
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary (magneticExtension (normalizedKernel Q)) Δ d
local notation "T₀" => Triple.Space (Primary (magneticExtension (normalizedKernel Q)) Δ d)
variable (s : System Q Δ)


open Triple (carry)
open Ward.Spin (frame_val)
local notation "hn" => (by simp : Matrix.transpose (-1:Tensor) * (-1) = 1)

theorem carry_neg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : Module.End ℝ E) (u : Triple.Space E) (i : Fin 3) :
    carry (-1) J u i = -J (u i) := by
  simp [Triple.carry_apply,Matrix.one_apply,ite_smul]

variable {s} {q : ℝ} {m : Fin 2}
    {v : Primary (magneticExtension (normalizedKernel Q)) Δ d}
    {w : Space (magneticExtension (normalizedKernel Q)) Δ}
local notation "A" => Motion.angle (base s d)
local notation "V" => Flux.rows (panel A q v)

theorem neg_force (s : System Q Δ) (q : ℝ)
    (hv : spatial G₀ Δ (-1) v.val = v.val) (p : Point 2) :
    carry (-1) (frame s hn) (force (base s d).angle q v p) =
      -force (base s d).angle q v p := by
  have hh (i j) : frame s hn (panel (base s d).angle q v i j) =
      panel (base s d).angle q v i j := Subtype.ext (Color.panel_fixed s hv q i j)
  apply PiLp.ext
  intro i
  rw [carry_neg,PiLp.neg_apply,force_apply,map_sum]
  simp only [map_smul,hh]

include s in
theorem force_odd (hv : spatial G₀ Δ (-1) v.val = v.val) {p : Point 2}
    (ha : Flux.Acts G₀ Δ d V m (fun _ => p) w) : w ∈ Color.parity Q Δ (-1) := by
  have hr := (contract_force s q v p).represents ha
  have hh := hr.frame hn
  change Represents (constant s d) m (carry (-1) (frame s hn) (force A q v p)) _ at hh
  rw [neg_force s q hv] at hh
  have hf := hr.smul (-1)
  rw [neg_one_smul] at hf
  exact Color.mem_parity.mpr (hh.unique hf)

theorem double_carry {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Motion E) (q : ℝ) (u : E) (R : Tensor)
    (h : ∀ p, D.next.move (-1) hn (force D.angle q u p) = -force D.angle q u p) :
    D.next.next.move (-1) hn (torque D.angle q u R) = torque D.angle q u R := by
  apply PiLp.ext
  intro i
  refine (carry_neg (D.next.move (-1) hn) (torque D.angle q u R) i).trans ?_
  exact (congrArg Neg.neg (h (R.col i))).trans (neg_neg _)

theorem fixed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Test s d E} {u : E}
    (h : Represents T m u w) (he : T.motion.move (-1) hn u = u) :
    spatial G₀ Δ (-1) w = w := by
  have hh := h.frame hn
  rw [he] at hh
  exact hh.unique h

include s in
theorem torque_even (hv : spatial G₀ Δ (-1) v.val = v.val) {R : Tensor}
    (ha : Flux.Acts G₀ Δ d V m (Flux.velocity R 0) w) : spatial G₀ Δ (-1) w = w := by
  refine fixed ((contract_torque s q v R).represents ha) ?_
  exact double_carry (base s d) q v R (fun p =>
    (base_move s hn _).trans (neg_force s q hv p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
