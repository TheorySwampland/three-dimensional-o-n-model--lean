module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Cartesian.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Majority
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Leading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Leading

/-! Choose the majority sign before summing the exterior charges.
The leading vector then depends only on the collapsing word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation QFTInfra.CFT Stress.Fusion
open Collision.Ring (spinUnit)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open scoped Topology

open Stress.Fusion.Odd (Full coeff append_comp grouped distinct_word)
open Stress.Fusion.Cartesian (group group_map group_perm length_group)
open Word (head_lattice pair_lattice)

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ} {m n : ℕ}

private theorem head_scaled {ν : State} (hν : Active ν) (z : UnitFn) (j : ℕ)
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

private theorem pair_scaled {ν : State} (hν : Active ν) (z : UnitFn) (j : ℕ)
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

namespace Sample

variable (h : Sample ν z K Δ c u)

include h in
theorem head (t : Bool) (w : ℂ) (k : Fin m → Fin 2)
    {y : Config 2 m} (hy : Function.Injective (Fin.cons 0 y)) :
    (∑ d, (w * coeff k d).re * reading K c (0 :: group y d t) (group y d (!t))) =
      ∑ i : Fin 2, (w * Charge.weight t i).re * (c ^ (m+1) *
        K (m+1) (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => 0))) := by
  have hi : Function.Injective (Fin.append y (fun _ : Fin 1 => (0:Point 2))) := by
    rw [← List.nodup_ofFn,List.ofFn_fin_append,List.nodup_append_comm]
    simpa [List.ofFn_succ] using List.nodup_ofFn.mpr hy
  have ht := tendsto_finsetSum Finset.univ fun d _ =>
    (h.site (P := 0 :: group y d t) (N := group y d (!t))
      (Cartesian.group_nodup hy d t)).const_mul (w * coeff k d).re
  refine tendsto_nhds_unique ht ((tendsto_finsetSum _ fun i _ =>
    (h.fixed (Fin.append k (fun _ : Fin 1 => i)) hi).const_mul
      (w * Charge.weight t i).re).congr fun j => ?_)
  simp only [append_comp,List.map_cons]
  simpa only [group_map] using!
    (head_scaled (h.control.free j) z j t w k (index j 0) (index j ∘ y)).symm

include h in
theorem reconstruct (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    {x : Config 2 n} {y : Config 2 m} (hi : Function.Injective (Fin.append y x))
    (t : (Fin n → Bool) → Bool) :
    c ^ (m+n) * K (m+n) (Fin.append k l) (Fin.append y x) =
      ∑ b, ∑ d, (coeff l b * coeff k d).re *
        reading K c (group x b (t b) ++ group y d (t b))
          (group x b (!(t b)) ++ group y d (!(t b))) := by
  have ht := tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun d _ =>
    (h.site (grouped hi b d (t b))).const_mul (coeff l b * coeff k d).re
  refine tendsto_nhds_unique (h.fixed (Fin.append k l) hi) (ht.congr fun j => ?_)
  simp only [append_comp,List.map_append]
  simpa only [group_map] using!
    (pair_scaled (h.control.free j) z j l k (index j ∘ x) (index j ∘ y) t).symm

include h in
theorem full (hk : Conformal K Δ) (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)
    (hΔ : 0 < Δ) : Full K Δ := by
  intro n l x hn hi
  let t := Stress.Fusion.Odd.majority x
  have hr (b : Fin n → Bool) := h.majority hk hK hΔ
    ((group_perm x b (t b)).nodup_iff.mp (List.nodup_ofFn.mpr hi))
    (Stress.Fusion.Odd.majority_lt x hn b)
  simp only [← Nat.cast_add,length_group] at hr
  choose L hL using hr
  let a (b : Fin n → Bool) (i : Fin 2) := L b * (coeff l b * Charge.weight (t b) i).re
  refine ⟨fun i => (∑ b, a b i) * c / c^n,fun m k y hy => ?_⟩
  let w (b : Fin n → Bool) (d : Fin m → Bool) := (coeff l b * coeff k d).re
  have ht := tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun d _ =>
    (hL b _ _ (Cartesian.group_nodup hy d (t b))).const_mul (w b d)
  have cp := h.pos
  refine ((ht.div_const (c ^ (m+n))).congr' ?_).mono_right ?_
  swap
  · apply le_of_eq
    congr 1
    let f (i : Fin 2) := K (m+1) (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => 0))
    trans (∑ b, L b * ∑ i : Fin 2, (coeff l b * Charge.weight (t b) i).re *
      (c ^ (m+1) * f i)) / c ^ (m+n)
    · refine congrArg (· / c ^ (m+n)) (Finset.sum_congr rfl fun b _ => ?_)
      unfold f
      rw [← h.head (t b) (coeff l b) k hy,Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
    simp only [a,f,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [pow_add,pow_one]
    field_simp
  filter_upwards [distinct_word hi hy] with s hs
  rw [div_eq_iff (pow_ne_zero _ cp.ne'),mul_assoc,mul_comm _ (c^(m+n)),h.reconstruct l k hs t]
  simp only [group_map,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
