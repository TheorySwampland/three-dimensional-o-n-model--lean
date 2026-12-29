module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair

/-! Each charged two-point function is twice its first real
component. In the chosen units, contraction of the inner
group preserves all its internal entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν K) {t : ℝ}

include h in
theorem pair (hp : UnitTwoPoint K Δ) {x y : Point 2} (he : x ≠ y) :
    reading K 1 [x] [y] = 2 * powerKernel Δ x y := by
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr he
  have hs := (h.spin (n := 2) ![0,0] hi).const_mul 2
  erw [hp 0 0 _ _ he,ite_eq_left rfl] at hs
  refine tendsto_nhds_unique (h.limit (P := [x]) (N := [y]) (by simp [he]))
    (hs.congr fun k => ?_)
  have hj : h.site k ∘ ![x,y] = ![h.site k x,h.site k y] := by
    funext i
    fin_cases i <;> rfl
  rw [hj,Equator.Magnetic.pair_formula h.free]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,ite_true]
  simp only [entry,List.map_cons,List.map_nil,Cloud.site,siteMoment_singleton h.free,
    Complex.ofReal_re,Ring.spinUnit,List.length_cons,List.length_nil]
  norm_num
  ring

include h in
theorem entry_map {I : Type} (A B : List I) (f : I → Point 2)
    (hi : (A.map f ++ B.map f).Nodup) :
    reading K 1 (A.map f) (B.map f) =
      ∑ l, Fusion.Charge.coefficient (Fusion.Charge.signs A.length B.length) l *
        K _ l (f ∘ Fin.append A.get B.get) := by
  have hj : Function.Injective (f ∘ Fin.append A.get B.get) := by
    rwa [← List.nodup_ofFn,← List.map_ofFn,List.ofFn_fin_append,List.ofFn_get,
      List.ofFn_get,List.map_append]
  refine tendsto_nhds_unique (h.limit hi) ?_
  simp only [entry,List.map_map,Fusion.Charge.site_expansion]
  exact tendsto_finsetSum _ fun l _ => (h.spin l hj).const_mul _

include h in
theorem scale (hk : Conformal K Δ) (ha : (A ++ B).Nodup) (ht : 0 < t) :
    (t^Δ)^(A.length + B.length) * reading K 1 (shrink t A) (shrink t B) =
      reading K 1 A B := by
  have hi : Function.Injective (Fin.append A.get B.get) := by
    rwa [← List.nodup_ofFn,List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  have hs : (A.map (t • ·) ++ B.map (t • ·)).Nodup := by
    rw [← List.map_append]
    exact ha.map (smul_right_injective _ ht.ne')
  rw [shrink,shrink,h.entry_map A B _ hs,reading,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd := (hk _ l _ hi).1 1 0 t (by simp) ht
  simp only [Matrix.one_mulVec,add_zero] at hd
  rw [Function.comp_def,hd,neg_mul,Real.rpow_neg ht.le,
    mul_comm ((A.length+B.length:ℕ):ℝ),Real.rpow_mul_natCast ht.le,
    one_pow,one_mul,mul_left_comm, mul_inv_cancel_left₀ (by positivity)]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
