module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Chart

/-! A planar mirror at distance four contracts the radial norm.
Dilation moves the plane farther away. -/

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


namespace Plane

variable {G : ScalarStressKernel 2 (Fin 2)} {t : ℝ} {ι : Type} [Fintype ι]

open Compressed (act moved act_half inverseShift)

theorem chart_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a : Word) : flow G Δ (1/4) (moved G Δ tip a) = act G Δ a (1/8,tip) := by
  have hh := Compressed.good tip_radius (Set.right_mem_Icc.mpr zero_le_one) a
  rw [one_smul,show Compressed.width 1 = 1/2 by unfold Compressed.width; norm_num] at hh
  have ht : UnitRadius (1/4) := ⟨by norm_num,by norm_num⟩
  rw [← act_half]
  simp only [act,Compressed.weight,map_smul,flow_state hc hb ht _ hh]
  rw [smul_smul,smul_smul,mul_right_comm,
    ← energy_mul Δ _ (by norm_num : (0:ℝ) < 1/2) ht.1]
  norm_num

theorem chart_contract (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (w : ι → Word) (c : ι → ℝ) :
    ‖combine w c (fun a => act G Δ a (1/8,tip))‖ ≤ ‖combine w c (vector G Δ)‖ := by
  refine le_trans (le_of_eq ?_) ((flow_contract hc hb (t := 1/4)
    ⟨by norm_num,by norm_num⟩ _).trans (Compressed.moved_bound hc hb tip_radius w c))
  simp only [combine,map_sum,map_smul,chart_flow hc hb]

theorem at_four (g : Geometry K Δ) (w : ι → Word) (c : ι → ℝ) :
    |reflect K w c 4| ≤ ‖combine w c (vector (magneticExtension K) Δ)‖^2 := by
  have he : reflect K w c 4 =
      ‖combine w c (fun a => act (magneticExtension K) Δ a (1/8,tip))‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_combine]
    simp only [chart_pair g.conformal,reflect,entry,spin,magneticExtension_spin]
    rfl
  rw [he,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (chart_contract g.conformal g.bounded w c) _

def innerWord (ht : UnitRadius t) (a : Word) :=
  (a.good.shrink ht.1 ht.2).word a.label

theorem innerWord_vector (g : Geometry K Δ) (ht : UnitRadius t) (a : Word) :
    energy Δ a.length t • vector (magneticExtension K) Δ (innerWord ht a) =
      flow (magneticExtension K) Δ t (vector (magneticExtension K) Δ a) := by
  rw [flow_vector g.conformal g.bounded ht]
  exact (congrArg (energy Δ a.length t • ·) (vector_eq_state _ _ _))

theorem entry_scale (g : Geometry K Δ) (hh : 2 ≤ h) (ht : UnitRadius t) (he : t*h = 4)
    (a b : Word) :
    energy Δ a.length t * energy Δ b.length t *
      entry K 4 (innerWord ht a) (innerWord ht b) = entry K h a b := by
  let x := Fin.append a.point (image h ∘ b.point)
  have hp : (fun i => t • (1:Tensor).mulVec (x i) + 0) =
      Fin.append (t • a.point) (image 4 ∘ (t • b.point)) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [x]
    | right i =>
      simp only [x,Fin.append_right,Matrix.one_mulVec,add_zero,Function.comp_apply,Pi.smul_apply]
      funext j
      by_cases hj : j = 2
      · simp only [Pi.smul_apply,smul_eq_mul,image,hj,ite_true]
        linarith only [he]
      simp [image,hj]
  have hd := dilate_spin g.conformal (Fin.append a.label b.label)
    (separated hh a b) 0 ht.1
  rw [hp] at hd
  simp only [spin,magneticExtension_spin] at hd
  change _ * K _ (Fin.append a.label b.label)
    (Fin.append (t • a.point) (image 4 ∘ (t • b.point))) = _
  erw [hd,← mul_assoc,energy_eq _ _ ht.1,energy_eq _ _ ht.1,← Real.rpow_add ht.1,
    ← Real.rpow_add ht.1,Nat.cast_add,
    show (a.length:ℝ) * Δ + b.length * Δ + -((a.length:ℝ)+b.length) * Δ = 0 by ring,
    Real.rpow_zero,one_mul]
  rfl

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
