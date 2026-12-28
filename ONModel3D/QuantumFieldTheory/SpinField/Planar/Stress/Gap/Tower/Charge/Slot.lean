module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Filtration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Transfer

/-! # The charge action at any slot of a separated word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι} {m : ℕ}
    {τ : Fin 3 × Fin 3 → ι} {A : Grading.Action E} {Δ B : ℝ}
    {y : Config 2 m} {g : Point 2 → ℝ}

open Tier.Ward (Velocity)

theorem Adjoins.slot (ha : Adjoins H τ ρ A) (hH : PointSource.Joint ν Y H)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (l : Fin m → ι) (hy : Function.Injective y) (i : Fin m)
    (x : E) (hx : l i = ρ x) (v : Velocity) (hg : Isolates y i g) :
    charge H τ l y (fun p => v.field (p-y i)) g =
      H m (Function.update l i (ρ (v.act A x))) y := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    have hi := hy.comp (Equiv.swap 0 i).injective
    rw [WardFlux.permute_mark] at hi
    rw [← Magnetic.charge_swap hH hn τ l hy 0 i, ← hH.permute hn _ hy (Equiv.swap 0 i),
      WardFlux.permute_mark i l,WardFlux.permute_mark i y,Magnetic.update_swap,hx]
    refine ha.center hH hν hn v x _ hi ⟨hg.smooth,hg.compact,hg.here,?_⟩
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => exact hg.there _ (Magnetic.tail_ne i j)

namespace Realization

variable (F : Realization P Δ B)

/-- A null summand can be removed from the measured slot under the
integral without changing the values at the marked points. -/
theorem charge_project (l : Fin m → F.Label) (hy : Function.Injective y)
    (i : Fin m) (x : E) (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    charge F.kernel F.stress (Function.update l i (F.point x)) y V g =
      charge F.kernel F.stress (Function.update l i (F.point (P.project x))) y V g := by
  refine integral_congr_ae ?_
  filter_upwards [eventually_all.mpr (fun i => volume.ae_ne (y i))] with p hp
  have hi : Function.Injective (Fin.cons p y) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨a,ha⟩ => hp a ha.symm,hy⟩
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h (u : F.Label) :
      Function.update (Fin.cons (F.stress (a,b)) l : Fin (m+1) → F.Label) i.succ u =
        Fin.cons (F.stress (a,b)) (Function.update l i u) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.cons_zero,Fin.cons_zero]
    | succ j => by_cases hj : j = i <;> simp [hj]
  have he := word_project F.readings F.joint F.degree F.point_eq
    (Fin.cons (F.stress (a,b)) l) i.succ hi x
  rw [h,h] at he
  exact congrArg (_ * ·) he

theorem slot (l : Fin m → F.Label) (hy : Function.Injective y) (i : Fin m)
    (x : E) (hx : l i = F.point x) (v : Velocity) (hg : Isolates y i g) :
    charge F.kernel F.stress l y (fun p => v.field (p-y i)) g =
      F.kernel m (Function.update l i (F.point (v.act F.action (P.project x)))) y := by
  have he := F.charge_project l hy i x (fun p => v.field (p-y i)) g
  rw [← hx,Function.update_eq_self] at he
  rw [he,F.adjoins.slot F.joint P.free F.readings.growing _ hy i (P.project x)
    (Function.update_self ..) v hg,Function.update_idem]

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
