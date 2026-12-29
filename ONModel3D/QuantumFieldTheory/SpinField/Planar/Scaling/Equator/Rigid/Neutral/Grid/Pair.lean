module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Dipole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import UniqueCFT.Conformal.LowOrderInversion

/-! For a single dipole the two integer readings are asymptotic,
without any hypothesis on the trace or a common scaling law. In
each cluster, radiality makes the equal distances sufficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : ℕ} {X Y : Fin (1+1) → Site}
    (hν : IsFreeBoundaryState betaChi ν)

private theorem signs_pair : signs 1 1 = ![true,false] := by funext i; fin_cases i <;> rfl

include hν

theorem entry_pair (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line Q 1) {x : Config 2 (1+1)} (hi : Function.Injective x) :
    entry Q x = ((2:ℝ) * (Real.sqrt (line Q 1))⁻¹ ^ 2) * line Q (radius (x 0 - x 1)) := by
  have he : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  have hn : x 0 ≠ x 1 := hi.ne (by decide)
  rw [entry, signs_pair, he, two_channel hν (Visible.samples hν hS hp hu hQ) hn,
    pair_read hν hS hp hQ hn]
  rfl

theorem Lift.pair_ratio {x y : Config 2 (1+1)} (hR : 0 < R)
    (hx : Lift R x X) (hy : Lift R y Y) (hi : Function.Injective x) (hj : Function.Injective y)
    (he : radius (x 0 - x 1) = radius (y 0 - y 1)) :
    Tendsto (fun k => raw ν Y k / raw ν X k) atTop (𝓝 1) := by
  obtain ⟨S,hS,_⟩ := exists_unique_latticeField 2 (fun _ => ⟨1,one_pos⟩)
  have hS' : IsRawField S := hS
  let a (k : ℕ) := reciprocal (R*(k+1)) (Nat.mul_pos hR (Nat.succ_pos _))
  have ha : Vanishing a := vanishing_reciprocal
    (r := fun k => R*(k+1)) (fun _ _ h => Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h) hR) _
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v,Q,hv,hl,_⟩ := probe_extract hν hS' plateau_ne_zero (ha.comp hu)
  have hw : Vanishing (a ∘ u ∘ v) := ha.comp (hu.comp hv.tendsto_atTop)
  have hQ : Q ∈ clusterLaws ν S plateau := ⟨_,hw,hl.1⟩
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hz := hg.unit hν hS' plateau_ne_zero hQ
  have hm : entry Q y = entry Q x := by
    rw [entry_pair hν hS' plateau_ne_zero hQ hz hj,
      entry_pair hν hS' plateau_ne_zero hQ hz hi, he]
  have hp : 0 < entry Q x := by
    rw [entry, signs_pair]
    exact two_positive hν hS' plateau_ne_zero hQ hz hi
  have ht := (hy.read hν hS' plateau_ne_zero hw hl.1 hz hR hj).div
    (hx.read hν hS' plateau_ne_zero hw hl.1 hz hR hi) hp.ne'
  rw [hm,div_self hp.ne'] at ht
  refine ⟨v,ht.congr fun j => ?_⟩
  rw [Pi.div_apply, mul_div_mul_left _ _ (pow_pos (axialUnit hν _).property _).ne']
  simp only [Function.comp_apply,a,scale_reciprocal hR (Nat.succ_pos _)]

theorem Matching.pair_ratio (h : Matching R X Y) (hR : 0 < R) :
    Tendsto (fun k => raw ν Y k / raw ν X k) atTop (𝓝 1) := by
  obtain ⟨x,hx,h₁,h₂⟩ := h.recover hR
  apply h₁.pair_ratio hν hR h₂ hx.1 hx.inverse.1
  have he : radius (positions x 0 - positions x 1) =
      radius (x 0 - x 1) / (radius (x 0) * radius (x 1)) :=
    UniqueCFT.radius_sub_inversion (hx.away 0) (hx.away 1)
  have ht : radius (x 0) * radius (x 1) = 1 := by
    have hs : (∏ i : Fin 2, radius (x i)) = 1 := hx.2
    rwa [Fin.prod_univ_two] at hs
  rw [he,ht,div_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
