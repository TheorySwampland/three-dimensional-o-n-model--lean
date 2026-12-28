module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Geometry

/-!
# Cartesian reconstruction in the continuum

The real limits and the charged limits are evaluated on identical
lattice representatives. Injectivity is preserved when the exterior
list is grouped by sign.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open scoped Topology ComplexConjugate


variable {n m : ℕ} {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {y : Config 2 n} {u v : Point 2}

theorem spin_limit (hc : Channel ν z K Δ c) (l : Fin m → Fin 2)
    {x : Config 2 m} (hi : Function.Injective x) :
    Tendsto (fun k => spinUnit z k ^ m * spinMoment (N := 2) ν l (index k ∘ x)) atTop
      (𝓝 (c ^ m * K m l x)) :=
  hc.spin m l x hi _ (Harmonic.Magnetic.vanishing tendsto_id) _
    (tendsto_pi_nhds.mpr fun j => representative_limit (x j))

theorem single_kernel (hc : Channel ν z K Δ c) (i : Fin 2) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons 0 y)) :
    c ^ (n + 1) * K (n + 1) (Fin.cons i l) (Fin.cons 0 y) =
      combine i l y (central (reading K c) 0) := by
  have ht := spin_limit hc (Fin.cons i l) hi
  have ht' : Tendsto (fun k => combine i l (index k ∘ y)
      (central (Cloud.site ν z k) (index k 0))) atTop
      (𝓝 (c ^ (n + 1) * K (n + 1) (Fin.cons i l) (Fin.cons 0 y))) := by
    refine ht.congr fun k => ?_
    rw [Fin.comp_cons]
    exact single_scaled hc.regular.free z k i l _ _
  refine tendsto_nhds_unique ht' ?_
  simp only [combine, central, group_map]
  refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun b _ => ?_
  have hsep := group_nodup hi b t
  exact (hc.site_limit (P := 0 :: group y b t) (N := group y b (!t)) hsep
    representative_limit).const_mul _

private theorem grouped_nodup (hi : Function.Injective (Fin.cons u (Fin.cons v (Fin.cons 0 y))))
    (b : Fin n → Bool) (t : Bool) :
    ((0 :: u :: group y b t) ++ (v :: group y b (!t))).Nodup ∧
      ((0 :: v :: group y b t) ++ (u :: group y b (!t))).Nodup := by
  let P := group y b t
  let N := group y b (!t)
  have hs := List.nodup_ofFn.mpr hi
  simp only [List.ofFn_cons] at hs
  have ht : (u :: v :: 0 :: (P ++ N)).Nodup :=
    ((((group_perm y b t).cons 0).cons v).cons u).nodup_iff.mp hs
  have h0 : (0 :: u :: v :: (P ++ N)).Nodup :=
    (List.nodup_middle (l₁ := [u, v]) (l₂ := P ++ N)).mp ht
  have h0' : (0 :: v :: u :: (P ++ N)).Nodup :=
    ((List.Perm.swap _ _ _).cons _).nodup_iff.mp h0
  exact ⟨((List.perm_middle.symm.cons _).cons _).nodup_iff.mp h0,
    ((List.perm_middle.symm.cons _).cons _).nodup_iff.mp h0'⟩

theorem pair_kernel (hc : Channel ν z K Δ c) (i : Fin 2) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons u (Fin.cons v (Fin.cons 0 y)))) :
    c ^ (n + 3) * (∑ a : Fin 2, K (n + 3) (Fin.cons a (Fin.cons a (Fin.cons i l)))
      (Fin.cons u (Fin.cons v (Fin.cons 0 y)))) =
      combine i l y (contracted (reading K c) 0 u v) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun a _ =>
    spin_limit hc (Fin.cons a (Fin.cons a (Fin.cons i l))) hi
  simp only [← Finset.mul_sum] at ht
  have ht' : Tendsto (fun k => combine i l (index k ∘ y)
      (contracted (Cloud.site ν z k) (index k 0) (index k u) (index k v))) atTop
      (𝓝 (c ^ (n + 3) * (∑ a : Fin 2, K (n + 3) (Fin.cons a (Fin.cons a (Fin.cons i l)))
        (Fin.cons u (Fin.cons v (Fin.cons 0 y)))))) := by
    refine ht.congr fun k => ?_
    simp only [Fin.comp_cons]
    exact pair_scaled hc.regular.free z k i l _ _ _ _
  refine tendsto_nhds_unique ht' ?_
  simp only [combine, contracted, group_map]
  refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun b _ => ?_
  obtain ⟨h₁, h₂⟩ := grouped_nodup hi b t
  exact (((hc.site_limit h₁ representative_limit).add
    (hc.site_limit h₂ representative_limit)).div_const 2).const_mul _

theorem eventually_injective (hi : Function.Injective (Fin.cons 0 y))
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      Function.Injective (Fin.cons (s • u) (Fin.cons (s • v) (Fin.cons 0 y))) := by
  have hs := List.nodup_ofFn.mpr hi
  rw [List.ofFn_cons] at hs
  filter_upwards [Fold.eventual_nodup (P := []) (N := List.ofFn y) hs hu hv huv] with s h
  rw [← List.nodup_ofFn, List.ofFn_cons, List.ofFn_cons, List.ofFn_cons]
  exact (List.nodup_middle (a := 0) (l₁ := [s • u, s • v]) (l₂ := List.ofFn y)).mpr h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian
end
