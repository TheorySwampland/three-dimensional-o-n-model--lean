module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Pair

/-! At fixed contraction, the inner and exterior marginal
limits retain their original values. A crossing carries exactly
one power of the contraction per magnetic leg. -/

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

theorem inner_limit (hk : Conformal K Δ) (ha : (A ++ B).Nodup) (ht : 0 < t) :
    Tendsto (fun k => (h.table Δ t k (A.map Sum.inl) (B.map Sum.inl)).re) atTop
      (𝓝 (reading K 1 A B)) := by
  have hi : (shrink t A ++ shrink t B).Nodup := by
    rw [shrink,shrink,← List.map_append]
    exact ha.map (smul_right_injective _ ht.ne')
  have hl := (h.limit hi).const_mul ((t^Δ)^(A.length+B.length))
  rw [h.scale hk ha ht] at hl
  refine hl.congr fun k => ?_
  simpa only [combine,List.map_nil,List.append_nil] using (h.joint Δ t k A B [] []).symm

theorem outer_limit (Δ t : ℝ) (ho : (P ++ N).Nodup) :
    Tendsto (fun k => (h.table Δ t k (P.map Sum.inr) (N.map Sum.inr)).re) atTop
      (𝓝 (reading K 1 P N)) := by
  refine (h.limit ho).congr fun k => ?_
  simpa only [combine,List.map_nil,List.nil_append,shrink,List.length_nil,zero_add,
    pow_zero,one_mul] using (h.joint Δ t k [] [] P N).symm

theorem inside (hp : UnitTwoPoint K Δ) (hk : Conformal K Δ)
    {x y : Point 2} (hx : x ≠ y) (ht : 0 < t) :
    Tendsto (fun k => (h.table Δ t k [.inl x] [.inl y]).re) atTop
      (𝓝 (2 * powerKernel Δ x y)) := by
  rw [← h.pair hp hx]
  exact h.inner_limit hk (A := [x]) (B := [y]) (by simp [hx]) ht

theorem outside (hp : UnitTwoPoint K Δ) (t : ℝ) {x y : Point 2} (hx : x ≠ y) :
    Tendsto (fun k => (h.table Δ t k [.inr x] [.inr y]).re) atTop
      (𝓝 (2 * powerKernel Δ x y)) := by
  rw [← h.pair hp hx]
  exact h.outer_limit Δ t (P := [x]) (N := [y]) (by simp [hx])

theorem crossing (Δ t : ℝ) (k : ℕ) (x y : Point 2) :
    (h.table Δ t k [.inl x] [.inr y]).re = h.entry k [t • x] [y] * t^Δ := by
  simp only [table,Collision.Stable.scaled,weight,place,raw,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,Sum.elim_inl,Sum.elim_inr,id_eq,
    Complex.re_ofReal_mul,Complex.ofReal_re,mul_comm]

theorem reverse (Δ t : ℝ) (k : ℕ) (x y : Point 2) :
    (h.table Δ t k [.inr y] [.inl x]).re = (h.table Δ t k [.inl x] [.inr y]).re := by
  rw [h.crossing]
  simp only [table,Collision.Stable.scaled,weight,place,raw,entry,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,one_mul,Sum.elim_inl,Sum.elim_inr,id_eq,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  rw [Cloud.site_comm,mul_comm]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
