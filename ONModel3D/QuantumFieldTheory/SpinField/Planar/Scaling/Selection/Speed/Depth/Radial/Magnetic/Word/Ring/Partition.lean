module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Physical

/-! Split any finite independent report law into its inner and
outer draws, retaining the original history and the ordering of
the output word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

def divide (A : Type) (h : n ≤ N) : Word A N ≃ Word A n × Outside A n N where
  toFun y := (extract h y,extra n y)
  invFun y := glue n N y.1 y.2
  left_inv := glue_extract h
  right_inv _ := Prod.ext (extract_glue h _ _) (extra_glue _ _)

theorem split_sum (h : n ≤ N) (f : Word A N → ℝ) :
    ∑ y, f y = ∑ a, ∑ b, f (glue n N a b) := by
  rw [← Equiv.sum_comp (divide A h).symm f,Fintype.sum_prod_type]
  rfl

def outside (K : Site → H → Law A) (z : Outside H n N) : Law (Outside A n N) :=
  Law.array fun i => K i.val (z i)

omit [Fintype H] in
theorem split_mass (K : Site → H → Law A) (hn : n ≤ N)
    (w : Word H N) (a : Word A n) (b : Outside A n N) :
    (Law.array fun i => K i.val (w i)).mass (glue n N a b) =
      (Law.array fun i => K i.val (extract hn w i)).mass a * (outside K (extra n w)).mass b := by
  let v := glue n N a b
  let f (i : Site) := if hi : i ∈ box N then (K i (w ⟨i,hi⟩)).mass (v ⟨i,hi⟩) else 1
  have h := Finset.prod_sdiff (f := f) (Cut.box_subset hn)
  rw [← prod_coe_sort (box N \ box n) f,← prod_coe_sort (box n) f,← prod_coe_sort (box N) f] at h
  have h₁ (i : ↥(outer n N)) : f i.val = (K i.val (extra n w i)).mass (extra n v i) := by
    simp only [f,extra,dite_eq_left (mem_sdiff.mp i.property).1]
  have h₂ (i : ↥(box n)) : f i.val = (K i.val (extract hn w i)).mass (extract hn v i) := by
    simp only [f,extract,dite_eq_left (Cut.box_subset hn i.property)]
  have h₃ (i : ↥(box N)) : f i.val = (K i.val (w i)).mass (v i) := by
    simp only [f,dite_eq_left i.property]
  change (∏ i : ↥(outer n N), f i.val) * (∏ i : ↥(box n), f i.val) =
    ∏ i : ↥(box N), f i.val at h
  simp_rw [h₁,h₂,h₃,show extra n v = b from extra_glue _ _,show extract hn v = a from extract_glue hn _ _] at h
  rw [mul_comm]
  exact h.symm

omit [Fintype H] in
theorem split_transition {r : ℕ} (K : Site → Word H r → Law A) (hn : n ≤ N)
    (w : Word (Word H r) N) (F : Word A N → ℝ) :
    ∑ y, (transition K w).mass y * F y =
      ∑ a, (transition K (extract hn w)).mass a *
        ∑ b, (outside K (extra n w)).mass b * F (glue n N a b) := by
  rw [split_sum hn]
  simp only [transition,split_mass K hn,mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
