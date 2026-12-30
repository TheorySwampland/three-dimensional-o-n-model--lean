module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Face

/-! The distant reflected word gives a uniformly bounded functional
on radial states. All powers of the dilation on its slots are
included before taking its norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open Stress.Multiple.Expansion (outerState outerState_pair outerState_norm)
open Stress.Insertion.Wick (count count_pos exterior)
open Stress.Insertion (orderedWeight orderedWeight_nonneg)

def outside (K : Kernel 2) (Δ h : ℝ) (b : Word) : Magnetic K Δ :=
  energy Δ b.length (2/h) • outerState (magneticExtension K) Δ b.label
    (magnify (2/h) (0,image h ∘ b.point))

def entry (K : Kernel 2) (h : ℝ) (a b : Word) :=
  K (a.length+b.length) (Fin.append a.label b.label) (Fin.append a.point (image h ∘ b.point))

variable (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ)
include g

theorem outside_norm (hw : WordBound Q) (hh : 2 ≤ h) (b : Word) :
    ‖outside r.K Δ h b‖ ≤ count b.length * cost Δ b := by
  have he := (scale_unit hh).1
  have hi := (image_injective h).comp b.distinct
  have hd := image_far hh b
  have hf := exterior he hd
  have hg := magnify_injective (p := (0,image h ∘ b.point)) he hi
  have hu := Dose.Sphere.majorize r hw he 0 b.label hi hd
  have hz := orderedWeight_nonneg Δ 0 (image h ∘ b.point)
  rw [outside,norm_smul,Real.norm_of_nonneg (energy_pos _ _ he).le,
    outerState_norm g.conformal _ hg hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (price hh (by linarith only [r.lower] : 0 ≤ Δ) b) (count_pos _).le)
  apply le_of_sq_le_sq _ (mul_nonneg (count_pos _).le hz)
  have h₀ := majorant_state g.conformal b.label hg hf
  rw [mul_pow,Real.sq_sqrt (by rw [h₀]; positivity)]
  exact hu

theorem outside_pair (hh : 2 ≤ h) (a b : Word) :
    ⟪flow (magneticExtension r.K) Δ (2/h) (vector (magneticExtension r.K) Δ a),
      outside r.K Δ h b⟫_ℝ = entry r.K h a b := by
  have ht := scale_unit hh
  let t := 2/h
  let y := image h ∘ b.point
  let x := Fin.append a.point y
  let l := Fin.append a.label b.label
  have he : Fin.append (t • a.point) (magnify t (0,y)) =
      fun i => t • (1:Tensor).mulVec (x i) + 0 := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [x,Fin.append_left]
    | right i => simp [x,magnify,Fin.append_right]
  have hm := (r.conformal _ l x (separated hh a b)).1 1 0 t (by simp) ht.1
  rw [← he] at hm
  have hy := magnify_injective (p := (0,y)) ht.1 ((image_injective h).comp b.distinct)
  have hf := exterior ht.1 (image_far hh b)
  rw [vector_eq_state,flow_state g.conformal g.bounded ht _ a.good,outside,
    real_inner_smul_left,real_inner_smul_right,outerState_pair g.conformal _
      (a.good.shrink ht.1 ht.2) _ hy hf]
  rw [spin,magneticExtension_spin]
  change energy Δ a.length t * (energy Δ b.length t * r.K _ l (Fin.append (t • a.point) (magnify t (0,y)))) =
    r.K _ l x
  rw [hm,← mul_assoc,← mul_assoc,energy_eq _ _ ht.1,energy_eq _ _ ht.1,
    ← Real.rpow_add ht.1,← Real.rpow_add ht.1,Nat.cast_add,
    show (a.length:ℝ) * Δ + b.length * Δ + -((a.length:ℝ) + b.length) * Δ = 0 by ring,
    Real.rpow_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
