module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Basis

/-!
# Continuum reconstruction with independently chosen orientations

Both the Cartesian lattice moments and the charged moments use the
same representatives of a separated continuum tuple. The conversion
factor per leg is kept explicit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open Fusion.Cartesian (coord coord_sum modes group length_group group_map group_perm
  modes_integral mode_product charged spin_limit)
open scoped Topology ComplexConjugate

variable {n m : ℕ} {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}

theorem append_comp {I J : Type} (f : I → J) (x : Fin n → I) (y : Fin m → I) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  cases i using Fin.addCases <;> simp only [Function.comp_apply,Fin.append_left,Fin.append_right]

theorem grouped {x : Config 2 n} {y : Config 2 m}
    (h : Function.Injective (Fin.append y x)) (b : Fin n → Bool) (d : Fin m → Bool)
    (t : Bool) :
    ((group x b t ++ group y d t) ++ (group x b (!t) ++ group y d (!t))).Nodup := by
  have hl := List.nodup_ofFn.mpr h
  rw [List.ofFn_fin_append] at hl
  have hp := ((group_perm x b t).append (group_perm y d t)).nodup_iff.mp
    (List.nodup_append_comm.mp hl)
  have hs : (group x b (!t) ++ group y d t).Perm (group y d t ++ group x b (!t)) :=
    List.perm_append_comm
  have hh := (hs.append_right (group y d (!t))).append_left (group x b t)
  simp only [List.append_assoc] at hp hh ⊢
  exact hh.nodup_iff.mp hp

theorem head_scaled (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (j : ℕ)
    (t : Bool) (w : ℂ) (k : Fin m → Fin 2) (p : Site) (y : Fin m → Site) :
    (∑ d, (w * coeff k d).re * Cloud.site ν z j (p :: group y d t) (group y d (!t))) =
      ∑ i : Fin 2, (w * Charge.weight t i).re * (spinUnit z j ^ (m + 1) *
        spinMoment (N := 2) ν (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => p))) := by
  have he := congrArg (spinUnit z j ^ (m+1) * ·) (head_lattice hν t w k p y)
  simp only [Finset.mul_sum] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Cloud.site,List.length_cons,Nat.add_right_comm,length_group,mul_left_comm]
    rfl
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem head_kernel (hc : Channel ν z K Δ c) (t : Bool) (w : ℂ)
    (k : Fin m → Fin 2) {y : Config 2 m} (hi : Function.Injective (Fin.cons 0 y)) :
    (∑ d, (w * coeff k d).re * reading K c (0 :: group y d t) (group y d (!t))) =
      ∑ i : Fin 2, (w * Charge.weight t i).re * (c ^ (m+1) *
        K (m+1) (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => 0))) := by
  have h₁ : Function.Injective (Fin.append y (fun _ : Fin 1 => (0:Point 2))) := by
    rw [← List.nodup_ofFn, List.ofFn_fin_append, List.nodup_append_comm]
    simpa [List.ofFn_succ] using List.nodup_ofFn.mpr hi
  have ht := tendsto_finsetSum Finset.univ fun d _ =>
    (hc.site_limit (P := 0 :: group y d t) (N := group y d (!t))
      (Cartesian.group_nodup hi d t) representative_limit).const_mul (w * coeff k d).re
  refine tendsto_nhds_unique ht ((tendsto_finsetSum _ fun i _ =>
    (spin_limit hc (Fin.append k (fun _ : Fin 1 => i)) h₁).const_mul
      (w * Charge.weight t i).re).congr fun j => ?_)
  simp only [append_comp,List.map_cons]
  simpa only [group_map] using!
    (head_scaled hc.regular.free z j t w k (index j 0) (index j ∘ y)).symm

theorem pair_scaled (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (j : ℕ)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) (x : Fin n → Site) (y : Fin m → Site)
    (t : (Fin n → Bool) → Bool) :
    spinUnit z j ^ (m+n) * spinMoment (N := 2) ν (Fin.append k l) (Fin.append y x) =
      ∑ b, ∑ d, (coeff l b * coeff k d).re *
        Cloud.site ν z j (group x b (t b) ++ group y d (t b))
          (group x b (!(t b)) ++ group y d (!(t b))) := by
  rw [pair_lattice hν l k x y t]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  have he : (group x b (t b)).length + (group y d (t b)).length +
      ((group x b (!(t b))).length + (group y d (!(t b))).length) = m+n := by
    rw [add_add_add_comm,length_group,length_group,add_comm]
  rw [Cloud.site,List.length_append,List.length_append,he,mul_left_comm]
  rfl

theorem pair_kernel (hc : Channel ν z K Δ c)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) {x : Config 2 n} {y : Config 2 m}
    (hi : Function.Injective (Fin.append y x)) (t : (Fin n → Bool) → Bool) :
    c ^ (m+n) * K (m+n) (Fin.append k l) (Fin.append y x) =
      ∑ b, ∑ d, (coeff l b * coeff k d).re *
        reading K c (group x b (t b) ++ group y d (t b))
          (group x b (!(t b)) ++ group y d (!(t b))) := by
  have ht := spin_limit hc (Fin.append k l) hi
  have hs := tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun d _ =>
    (hc.site_limit (grouped hi b d (t b)) representative_limit).const_mul
      (coeff l b * coeff k d).re
  refine tendsto_nhds_unique ht (hs.congr fun j => ?_)
  simp only [append_comp,List.map_append]
  simpa only [group_map] using!
    (pair_scaled hc.regular.free z j l k (index j ∘ x) (index j ∘ y) t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
