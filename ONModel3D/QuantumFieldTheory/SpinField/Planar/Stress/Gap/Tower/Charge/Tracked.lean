module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend

/-! # From a countable family of matches to all sufficiently small shells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {τ : Fin 3 × Fin 3 → ι}
    {i j : ι} {v : Tier.Ward.Velocity} {t h : ℝ} {m : ℕ} {y : Config 2 m}

/-- The sequence of mirrors only serves to find one shell inside the nearest
external insertion. The empty-charge law then removes the choice of radius. -/
theorem Tracked
    (mh : ∀ q : ℕ, Matches ν Y i j τ v (accuracy q) (16 * accuracy q))
    (hE : Empty H τ) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ a, ∃ p, (Y a).Degree p) (hj : PointSource.Joint ν Y H)
    (l : Fin m → ι) (y : Config 2 m) (hy : Function.Injective (withCenter y)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t l y =
        H (m+1) (Fin.cons j l) (withCenter y) := by
  obtain ⟨hnz,hi⟩ := Fin.cons_injective_iff.mp hy
  have small : ∀ᶠ q in atTop, ∀ a, 2 * accuracy q < radius (y a) := by
    refine eventually_all.mpr fun a => ?_
    have hp := Geometry.radius_pos (show y a ≠ 0 from fun e => hnz ⟨a,e⟩)
    exact (accuracy_zero.const_mul 2).eventually_lt_const (by simpa using hp)
  obtain ⟨q,hq⟩ := small.exists
  have he := (mh q).result hν ht hn hd hj (accuracy_pos q) le_rfl l hi hq
  filter_upwards [Ioo_mem_nhdsGT (accuracy_pos q)] with t ht
  have ht' (a) : 2*t < radius (y a) :=
    (mul_lt_mul_of_pos_left ht.2 zero_lt_two).trans (hq a)
  exact (hE.result hj i l hi v.smooth v.killing (fun r _ => v.homogeneous r)
    ht.1 (accuracy_pos q) ht' hq).trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
