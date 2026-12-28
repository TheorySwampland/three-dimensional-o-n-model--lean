module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound

/-!
# Reduction to a finite set of symmetric polarizations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Insertion (pair pair_symm sum_pair)

variable {m : ℕ} {x : Point 2} {y : Config 2 m} {T : Moving} {A : Tensor}

theorem Regular.entries (h : Regular T) (l : Fin m → Fin 2) (hA : A.IsSymm)
    (hi : Function.Injective (withCenter (Fin.cons x y))) :
    T m A l x y = ∑ k : Fin 3 × Fin 3, A k.1 k.2 / 2 * T m (pair k) l x y := by
  obtain ⟨L,hL⟩ := h.linear l x y hi
  simp_rw [hL A hA, fun k => hL _ (pair_symm k)]
  conv_lhs => rw [← sum_pair A hA, map_sum]
  simp only [map_smul,smul_eq_mul]

theorem eventually_apart {ι : Type*} {f : Filter ι} {X : ι → Point 2}
    {Y : ι → Config 2 m} (hx : Tendsto X f (𝓝 x)) (hy : Tendsto Y f (𝓝 y))
    (hi : Function.Injective (withCenter (Fin.cons x y))) :
    ∀ᶠ i in f, Function.Injective (withCenter (Fin.cons (X i) (Y i))) := by
  have ht : Tendsto (fun i => Fin.cons (X i) (Y i)) f (𝓝 (Fin.cons x y : Config 2 (m+1))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hx
    | succ i => simpa only [Fin.cons_succ] using tendsto_pi_nhds.mp hy i
  obtain ⟨_,hb⟩ := (eventually_band ht hi).exists
  exact hb.mono fun _ h => band_distinct h

theorem Regular.tendsto (h : Regular T) (l : Fin m → Fin 2)
    {ι : Type*} {f : Filter ι} {X : ι → Point 2} {Y : ι → Config 2 m} {D : ι → Tensor}
    (hD : Tendsto D f (𝓝 A)) (hx : Tendsto X f (𝓝 x)) (hy : Tendsto Y f (𝓝 y))
    (hs : ∀ᶠ i in f, (D i).IsSymm) (hA : A.IsSymm)
    (hi : Function.Injective (withCenter (Fin.cons x y))) :
    Tendsto (fun i => T m (D i) l (X i) (Y i)) f (𝓝 (T m A l x y)) := by
  rw [h.entries l hA hi]
  have he : (fun i => T m (D i) l (X i) (Y i)) =ᶠ[f] fun i =>
      ∑ k : Fin 3 × Fin 3, D i k.1 k.2 / 2 * T m (pair k) l (X i) (Y i) := by
    filter_upwards [hs,eventually_apart hx hy hi] with i hs' hi' using h.entries l hs' hi'
  refine Tendsto.congr' he.symm (tendsto_finsetSum _ fun k _ => ?_)
  have hc : Continuous (fun M : Tensor => M k.1 k.2) :=
    (continuous_apply k.2).comp (continuous_apply k.1)
  exact (((hc.tendsto A).comp hD).div_const 2).mul
    ((h.analytic l _ (pair_symm k) x y hi).continuousAt.tendsto.comp (hx.prodMk_nhds hy))

theorem Regular.continuousOn (h : Regular T) (l : Fin m → Fin 2)
    {s : Set (Point 2)} {D : Point 2 → Tensor} (hD : ContinuousOn D s)
    (hs : ∀ x ∈ s, (D x).IsSymm)
    (hi : ∀ x ∈ s, Function.Injective (withCenter (Fin.cons x y))) :
    ContinuousOn (fun x => T m (D x) l x y) s := by
  intro x hx
  exact h.tendsto l (hD x hx) continuousWithinAt_id tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono hs) (hs x hx) (hi x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
