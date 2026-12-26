module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic

/-! Restrict the cutoff to the finite graph. In each summation index
the weights outside the dose support vanish, so the same near pairs
and separated triples contribute in every containing volume. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

def cut (Λ : Finset Site) (A : Finset (Site × Site)) : Finset (↥Λ × ↥Λ) :=
  Finset.univ.filter fun ij => (ij.1.val,ij.2.val) ∈ A

variable {Λ : Finset Site} {w : Dose}

theorem mem_cut (A : Finset (Site × Site)) (ij : ↥Λ × ↥Λ) :
    ij ∈ cut Λ A ↔ (ij.1.val,ij.2.val) ∈ A := by
  simp [cut]

theorem apart_cut (A : Finset (Site × Site)) (a : ↥Λ × ↥Λ × ↥Λ) :
    Response.apart (cut Λ A) a ↔ Response.apart A (a.1.val,a.2.1.val,a.2.2.val) := by
  simp only [Response.apart,mem_cut]

private theorem sum_pair (hw : w.support ⊆ Λ) (F : Site → Site → ℝ) :
    (∑ ij : ↥Λ × ↥Λ, field Λ w ij.1 * field Λ w ij.2 * F ij.1.val ij.2.val) =
      ∑ ij ∈ w.support ×ˢ w.support, w ij.1 * w ij.2 * F ij.1 ij.2 := by
  rw [Fintype.sum_prod_type,Finset.sum_product]
  simp only [mul_assoc,← Finset.mul_sum,sum_field hw]
  exact sum_field hw (fun i => ∑ j ∈ w.support, w j * F i j)

private theorem sum_triple (hw : w.support ⊆ Λ) (F : Site → Site → Site → ℝ) :
    (∑ a : ↥Λ × ↥Λ × ↥Λ, field Λ w a.1 * field Λ w a.2.1 * field Λ w a.2.2 *
        F a.1.val a.2.1.val a.2.2.val) =
      ∑ a ∈ w.support ×ˢ w.support ×ˢ w.support, w a.1 * w a.2.1 * w a.2.2 *
        F a.1 a.2.1 a.2.2 := by
  rw [Fintype.sum_prod_type,Finset.sum_product]
  have hh (i : Site) := sum_pair hw (F i)
  simp only [mul_assoc] at hh
  simp only [mul_assoc,← Finset.mul_sum,hh]
  exact sum_field hw (fun i => ∑ jk ∈ w.support ×ˢ w.support, w jk.1 * (w jk.2 * F i jk.1 jk.2))

theorem sum_near (hw : w.support ⊆ Λ) (A : Finset (Site × Site)) (F : Site → Site → ℝ) :
    (∑ ij ∈ cut Λ A, field Λ w ij.1 * field Λ w ij.2 * F ij.1.val ij.2.val) =
      ∑ ij ∈ near w A, w ij.1 * w ij.2 * F ij.1 ij.2 := by
  rw [cut,Finset.sum_filter,near,← Finset.filter_mem_eq_inter,Finset.sum_filter]
  simpa only [mul_ite,mul_zero] using sum_pair hw (fun i j => if (i,j) ∈ A then F i j else 0)

theorem sum_far (hw : w.support ⊆ Λ) (A : Finset (Site × Site)) (F : Site → Site → Site → ℝ) :
    (∑ a ∈ Response.separated (cut Λ A), field Λ w a.1 * field Λ w a.2.1 * field Λ w a.2.2 *
        F a.1.val a.2.1.val a.2.2.val) =
      ∑ a ∈ far w A, w a.1 * w a.2.1 * w a.2.2 * F a.1 a.2.1 a.2.2 := by
  classical
  rw [Response.separated,Finset.sum_filter,far,Finset.sum_filter]
  simp only [apart_cut]
  simpa only [mul_ite,mul_zero] using
    sum_triple hw (fun i j k => if Response.apart A (i,j,k) then F i j k else 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
