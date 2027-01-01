module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law

/-! Evaluate the product of transported magnetic tokens, using
the order of the same flattening that is used for the integral. -/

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

open Mark (Leg token)

variable (k : Fin m → ℕ) (x : Tuple k)

def magnetic (j : Fin m) (l : Fin (k j)) (h : 0 < (d j).scale (x j l)) : Leg :=
  ((d j).site (x j l),⟨(d j).scale (x j l) * (t.layout.unitAt (x j) l).val,
    mul_pos h (t.layout.unitAt (x j) l).property⟩,(d j).color)

theorem tokens (φ : Mark.Space ℝ →ₗ[ℝ] ℝ) (ha : Mark.Agrees φ K Δ)
    (hs : Mobius.Table.Symmetric K) (hp : ∀ j l, 0 < (d j).scale (x j l))
    (hi : Function.Injective (fun j => (d (source k j)).site (flatten k x j))) :
    φ (∏ j, ∏ l, token ℝ (magnetic t d k x j l (hp j l))) =
      K (count k) (fun j => (d (source k j)).color)
        (fun j => (d (source k j)).site (flatten k x j)) *
        ∏ i, ∏ l, ((d i).scale (x i l) * (t.layout.unitAt (x i) l).val)^Δ := by
  let e := Fintype.equivFin (Copies k)
  let a := fun z : Copies k => magnetic t d k x z.1 z.2 (hp z.1 z.2)
  let w : Family := ⟨count k,fun j => .inl (a (e.symm j))⟩
  have hx (j : Fin (count k)) : x (e.symm j).1 (e.symm j).2 = flatten k x j := by
    simpa only [e,Equiv.apply_symm_apply] using (flatten_apply k x (e.symm j)).symm
  have he : Letter.Period.Magnetic.Short.locations w =
      fun j => (d (source k j)).site (flatten k x j) := by
    funext j
    exact congrArg _ (hx j)
  have hu : Function.Injective (Letter.Period.Magnetic.Short.locations w) := he.symm ▸ hi
  have hw : Mark.word ℝ w ∈ Mark.inside ℝ :=
    Submodule.subset_span ⟨w,⟨fun _ => rfl,hu⟩,rfl⟩
  have hb : Mark.word ℝ w = ∏ j, ∏ l, token ℝ (magnetic t d k x j l (hp j l)) :=
    (e.symm.prod_comp (fun z => token ℝ (a z))).trans (Fintype.prod_sigma _)
  rw [← hb,ha _ hw,Letter.Period.Magnetic.Short.Free.encode_monic,map_smul,smul_eq_mul,
    Mobius.Table.value_monic hs _ hu,he,mul_comm]
  refine congrArg (_ * ·) ?_
  exact (e.symm.prod_comp (fun z => (a z).2.1.val ^ Δ)).trans (Fintype.prod_sigma _)

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
