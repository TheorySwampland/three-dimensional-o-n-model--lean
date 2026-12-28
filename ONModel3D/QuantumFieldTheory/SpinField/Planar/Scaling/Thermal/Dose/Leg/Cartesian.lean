module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Coefficient
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Leading

/-! Cartesian form of the first odd coefficient, including packets
through zero. The exterior is arbitrary, and the coefficient can
be read off canonically from the two real components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress.Fusion
open QFTInfra.Foundation
open Collision.Ring (factor spinUnit Stack)
open Collision.Odd (Target singleAt blend)
open NonGaussian.Harmonic.Spatial (index point)
open NonGaussian.Harmonic.Magnetic (mesh vanishing)
open Stress.Fusion.Charge (reading representative_limit)
open Bond (price)
open scoped Topology

open Stress.Fusion.Odd (Full coeff append_comp head_scaled pair_scaled grouped distinct_word)
open Cartesian (group group_map group_perm length_group)
open Stress.Fixed.Construction (isOpen_injective_config)
open Crossing (Spectrum)

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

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
    (head_scaled h.control.free z j t w k (index j 0) (index j ∘ y)).symm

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
    (pair_scaled h.control.free z j l k (index j ∘ x) (index j ∘ y) t).symm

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

theorem full {Q : FieldLaw 2} {μ : Spectrum} {S : LatticeFamily} {f : RealTest}
    {hS : IsRawField S} (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (hQ : Q ∈ clusterLaws ν S f) (d : Bond.Radial Q Δ μ) :
    Full d.K Δ := by
  obtain ⟨u,h⟩ := sample hν hf hb hQ d
  exact h.full d.conformal (fun m l _ hy => (d.separated m l).1.continuousOn.continuousAt
    ((isOpen_injective_config _).mem_nhds hy)) (by linarith only [d.lower])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
