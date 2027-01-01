module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Scalar
import NonzeroQFT.AngularVolume
import Mathlib.Tactic.Ring

/-! An atomic identity on collision-free configurations suffices
for all the signed graph powers of an array of local tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Expansion
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

open Column Finset Metric
open Critical.Interaction (Kernel)

variable {m : ℕ} (t : Column.Kit F u Δ η)
    (d : Fin m → Input Δ) {K : Kernel 2} {f : (Fin m → Mass F u) → ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

def Atomic (K : Kernel 2) (f : (Fin m → Mass F u) → ℝ) := ∀ k : Fin m → ℕ,
  ∀ x : Tuple k, (∀ i, Good t.q (x i)) →
  f (fun i => point η (t.layout.diagram (fun _ => (d i).color) (x i))) =
    K (count k) (fun j => (d (source k j)).color)
      (fun j => (d (source k j)).site (flatten k x j)) *
    ∏ i, ∏ l, ((d i).scale (x i l) * (t.layout.unitAt (x i) l).val)^Δ

theorem cancel (j : Fin m) (x : Point 2) {r : ℝ} (hr : 0 < r) :
    ((d j).test x * r^(-Δ)) * ((d j).scale x * r)^Δ =
      (d j).scale x ^ Δ * (d j).test x := by
  by_cases hz : (d j).test x = 0
  · simp [hz]
  have hs := (d j).leg.valid.pos _ ((d j).leg.source hz)
  rw [Real.mul_rpow hs.le hr.le]
  have hr' : r^(-Δ) * r^Δ = 1 := by rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero]
  rw [← one_mul ((d j).scale x ^ Δ * (d j).test x),← hr']
  ring

theorem atomic_ae (hd : ∀ i, (d i).test = t.bump) (hf : Separate f)
    (h : Atomic t d K f) (k : Fin m → ℕ) :
    ∀ᵐ x : Tuple k, f (fun i => t.source (d i).color (x i)) = density d K k (flatten k x) := by
  filter_upwards [(flatten_preserving k).quasiMeasurePreserving.ae
    (ae_injective_config (count k))] with x hx
  have hin (i : Fin m) : Function.Injective (x i) := by
    intro a b hab
    have he := congrArg (fun z : Copies k => z.2.val) ((Fintype.equivFin (Copies k)).injective
      (@hx (Fintype.equivFin (Copies k) ⟨i,a⟩) (Fintype.equivFin (Copies k) ⟨i,b⟩)
        (by rw [flatten_apply,flatten_apply]; exact hab)))
    exact Fin.ext he
  rw [density,flatten_product k (fun i y => (d i).scale y ^ Δ * (d i).test y)]
  by_cases hg : ∀ i, Good t.q (x i)
  · simp only [Column.Kit.source,ite_eq_left (hg _)]
    rw [separate_smul hf,h k x hg,mul_left_comm]
    refine congrArg (_ * ·) ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    simpa only [hd] using cancel d i (x i l) (t.layout.unitAt (x i) l).property
  push Not at hg
  obtain ⟨i,hi⟩ := hg
  rw [separate_zero hf _ i (by simp [Column.Kit.source,hi])]
  have hz : ∃ j, t.bump (x i j) = 0 := by
    by_contra! hn
    exact hi (Initial.good _ (hin i) fun j => mem_closedBall_zero_iff.mp (t.unit_bump.support (hn j)))
  obtain ⟨j,hj⟩ := hz
  rw [prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by rw [hd,hj,mul_zero])),mul_zero]

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
