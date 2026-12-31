module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Slice
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Term
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Local

/-! The outside test and the inside observation factor out of the
component average. Only the density of the marked configuration
remains in that average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open FixedCenter.Large
open ExternalField (Profile action)
open ShortArm.Flag (Bond axis)
open Cut (cube outer Factor)
open Resample (put)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

def density (β : ℝ) (a : Fin N) (w : Profile N) (U : Finset Site) (D : Finset Bond)
    (σ : Pattern N Λ) : ℝ :=
  Flag.weight β (outer Λ U) (axis a σ) D * Real.exp (action β Λ w 0 σ)

theorem marks_put (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ) (D : Finset Bond)
    (σ : Pattern N Λ) (τ : Pattern N (box r)) :
    Flag.weight β (outer Λ (cube z r)) (axis a (put hi σ τ)) D =
      Flag.weight β (outer Λ (cube z r)) (axis a σ) D :=
  Flag.weight_bonds_congr (Λ := Λ \ cube z r)
    (fun x hx => Resample.axis_out a hi σ τ x (Finset.mem_sdiff.mp hx).2) β D

theorem separate (β : ℝ) (a : Fin N) (hi : cube z r ⊆ Λ) (w : Profile N)
    (D : Finset Bond) {ψ : Pattern N Λ → ℝ} (hψ : Factor a (cube z r) ψ)
    (F : Pattern N (box r) → ℝ) (σ : Pattern N Λ) (τ : Pattern N (box r)) :
    sweep a (cube z r) D (Exchange.term β a w (outer Λ (cube z r)) D
      (fun s => ψ s * F (Cut.take hi s))) (put hi σ τ) =
      ψ σ * F τ * sweep a (cube z r) D (density β a w (cube z r) D) (put hi σ τ) := by
  have he : ψ (put hi σ τ) = ψ σ := hψ.away _ _ (Resample.put_out hi σ τ)
  rw [sweep,sweep,← avg_const_mul]
  refine congrArg avg (funext fun ε => ?_)
  rw [Exchange.term,hψ.blind,he,take_flip,Resample.take_put,density,mul_assoc (ψ σ * F τ)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit
end
