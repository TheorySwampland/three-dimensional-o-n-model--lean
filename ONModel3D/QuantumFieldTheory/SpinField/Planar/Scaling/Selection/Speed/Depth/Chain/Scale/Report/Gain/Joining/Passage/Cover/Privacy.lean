module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Wall

/-! The private channel factors pointwise on each missing suffix.
An exterior conditional law therefore depends only on the mixed
visible symbols. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open Carrier.Balance (tape)
open UniqueCFT.Report (Law)
open scoped Classical

variable {F U C : Type} [Fintype F] [Fintype U] {K : F → Law U} {b : U → C}
    {V D S T : Finset Site} {x y z : Trace.Pattern (F × U) V}

theorem Private.patch_ratio (h : Private K b) (p : Law (Trace.Pattern F V))
    (hx : wall D S z = wall D S x)
    (hc : ∀ j : ↥V, j.val ∈ D → j.val ∉ S → b (x j).2 = b (y j).2) :
    (tape p K).mass z * (tape p K).mass (patch D y x) =
      (tape p K).mass (patch D y z) * (tape p K).mass x := by
  let q (w : Trace.Pattern (F × U) V) (j : ↥V) := (K (w j).1).mass (w j).2
  change (p.mass (Prod.fst ∘ z) * ∏ j, q z j) *
      (p.mass (Prod.fst ∘ x) * ∏ j, q (patch D y x) j) =
    (p.mass (Prod.fst ∘ z) * ∏ j, q (patch D y z) j) *
      (p.mass (Prod.fst ∘ x) * ∏ j, q x j)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (p.mass _) (∏ j, q (patch D y z) j),
    ← prod_mul_distrib,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  by_cases hj : j.val ∈ D
  · obtain ⟨hu,hf⟩ := wall_iff.mp hx j hj
    simp only [q,patch,ite_eq_left hj,hu]
    by_cases hs : j.val ∈ S
    · rw [hf hs,mul_comm]
    exact h _ _ _ _ (hc j hj hs)
  simp only [q,patch,ite_eq_right hj]

theorem Private.exterior (h : Private K b) (p : Law (Trace.Pattern F V))
    (ht : Disjoint T D)
    (hv : ∀ j : ↥V, j.val ∈ D → (j.val ∈ S → (x j).1 = (y j).1) ∧
      (j.val ∉ S → b (x j).2 = b (y j).2)) :
    Trace.conditional univ (tape p K).mass (wall D S) (keep T) (wall D S x) =
      Trace.conditional univ (tape p K).mass (wall D S) (keep T) (wall D S y) := by
  exact (patch_change ht (fun j hj => (hv j hj).1)).same
    (patch_change ht (fun j hj hs => ((hv j hj).1 hs).symm))
    ((tape p K).positive (patch D y x)) ((tape p K).positive x)
    (fun _ hx => h.patch_ratio p hx (fun j hj => (hv j hj).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
