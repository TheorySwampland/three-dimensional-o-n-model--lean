module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Reconstruction

/-!
# The lowest term of an arbitrary odd Cartesian word

The majority charge is selected before inserting the exterior word.
Its coefficient is therefore independent of the number, colors and
locations of exterior spins. No restriction on the exterior parity
is needed.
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
open QFTInfra.CFT

def Full (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), _root_.Odd n →
    Function.Injective x → ∃ a : Fin 2 → ℝ,
    ∀ (m : ℕ) (k : Fin m → Fin 2) (y : Config 2 m), Function.Injective (Fin.cons 0 y) →
    Tendsto (fun s : ℝ => s ^ (((n:ℝ)-1) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) (𝓝[>] 0)
      (𝓝 (∑ i : Fin 2, a i *
        K (m+1) (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => 0))))

theorem distinct_word {x : Config 2 n} {y : Config 2 m}
    (hi : Function.Injective x) (hj : Function.Injective (Fin.cons 0 y)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Function.Injective (Fin.append y ((s • ·) ∘ x)) := by
  have hx := List.nodup_ofFn.mpr hi
  have hy := List.nodup_ofFn.mpr hj
  rw [List.ofFn_cons] at hy
  have h := distinct (A := List.ofFn x) (B := []) (P := List.ofFn y) (N := [])
    (by simpa only [List.append_nil] using hx)
    (by simpa only [List.append_nil] using hy)
  filter_upwards [h] with s hs
  rw [← List.nodup_ofFn,List.ofFn_fin_append,List.nodup_append_comm,← List.map_ofFn]
  simpa only [shrink,List.map_nil,List.append_nil] using hs

private def majority (x : Config 2 n) (b : Fin n → Bool) : Bool :=
  decide ((group x b false).length < (group x b true).length)

private theorem majority_lt (x : Config 2 n) (hn : _root_.Odd n) (b : Fin n → Bool) :
    (group x b (!(majority x b))).length < (group x b (majority x b)).length := by
  have hh := length_group x b true
  simp only [Bool.not_true] at hh
  obtain ⟨k,hk⟩ := hn
  by_cases h : (group x b false).length < (group x b true).length
  · simpa only [majority,decide_eq_true h,Bool.not_true] using h
  simp only [majority,decide_eq_false h,Bool.not_false]
  omega

private theorem choose_leading (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y) (hΔ : 0 < Δ)
    {x : Config 2 n} (hn : _root_.Odd n) (hi : Function.Injective x)
    (b : Fin n → Bool) :
    ∃ L : ℝ, ∀ P N : List (Point 2), (0 :: (P ++ N)).Nodup →
    Tendsto (fun s : ℝ => s ^ (((n:ℝ)-1)*Δ) *
      reading K c (shrink s (group x b (majority x b)) ++ P)
        (shrink s (group x b (!(majority x b))) ++ N)) (𝓝[>] 0)
      (𝓝 (L * reading K c (0::P) N)) := by
  have h := oriented_limit hc hk hK hΔ ((group_perm x b (majority x b)).nodup_iff.mp (List.nodup_ofFn.mpr hi))
    (majority_lt x hn b)
  simpa only [← Nat.cast_add,length_group] using h

theorem full_of_channel (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)
    (hΔ : 0 < Δ) : Full K Δ := by
  intro n l x hn hi
  choose L hL using choose_leading hc hk hK hΔ hn hi
  let t := majority x
  let a (i : Fin 2) := (∑ b, L b * (coeff l b * Charge.weight (t b) i).re) * c / c ^ n
  refine ⟨a, fun m k y hj => ?_⟩
  let w (b : Fin n → Bool) (d : Fin m → Bool) := (coeff l b * coeff k d).re
  let U (b : Fin n → Bool) (d : Fin m → Bool) :=
    reading K c (0 :: group y d (t b)) (group y d (!(t b)))
  let f (i : Fin 2) := K (m+1) (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => 0))
  have cp := hc.pos
  have hsum : (∑ b, ∑ d, w b d * (L b * U b d)) / c ^ (m+n) = ∑ i, a i * f i := by
    calc
      _ = (∑ b, L b * ∑ i : Fin 2, (coeff l b * Charge.weight (t b) i).re *
          (c ^ (m+1) * f i)) / c ^ (m+n) := by
        refine congrArg (· / c ^ (m+n)) (Finset.sum_congr rfl fun b _ => ?_)
        unfold f
        rw [← head_kernel hc (t b) (coeff l b) k hj,Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
      _ = _ := by
        simp only [a,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [pow_add,pow_one]
        field_simp
  have ht := tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun d _ =>
    (hL b _ _ (Cartesian.group_nodup hj d (t b))).const_mul (w b d)
  have hp := ht.div_const (c ^ (m+n))
  change Tendsto _ _ (𝓝 (∑ i, a i * f i))
  rw [← hsum]
  refine hp.congr' ?_
  filter_upwards [distinct_word hi hj] with s hs
  rw [div_eq_iff (pow_ne_zero _ cp.ne'),mul_assoc,mul_comm _ (c^(m+n)),pair_kernel hc l k hs t]
  simp only [group_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  exact mul_left_comm _ _ _

theorem Full.leading (h : Full K Δ) : Leading K Δ := by
  intro n l x hn hi
  have hx := List.nodup_ofFn.mpr hi
  rw [List.ofFn_cons] at hx
  exact h n l x hn (List.nodup_ofFn.mp (List.nodup_cons.mp hx).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
