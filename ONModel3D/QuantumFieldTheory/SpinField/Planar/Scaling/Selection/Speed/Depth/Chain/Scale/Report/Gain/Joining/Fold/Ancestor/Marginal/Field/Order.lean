module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Curve

/-! The degree n+1 coefficient sees the last input only in a linear form. The two evaluations use the very same ordered expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

variable {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    {n d : ℕ} {P : E → V}

private def degree (w : Fin d → Fin (n+1)) := ∑ j, ((w j).val+1)

private theorem bounded (hd : d ≤ n+1) (w : Fin d → Fin (n+1)) :
    degree w ≤ (n+1)^2 := by
  calc
    _ ≤ ∑ _j : Fin d, (n+1) := sum_le_sum fun j _ => (w j).isLt
    _ = d*(n+1) := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hd

private theorem weights (h : Form d P) (hd : d ≤ n+1) (v : ℕ → E) :
    ∃ L : (Fin d → Fin (n+1)) → V, ∀ a : Fin (n+1) → ℝ,
      extract ((n+1)^2) (n+1)
        (fun t => P (∑ i : Fin (n+1), (t^(i.val+1)*a i) • v i.val)) =
      ∑ w with degree w = n+1, (∏ j, a (w j)) • L w := by
  obtain ⟨L,hL⟩ := h (fun i : Fin (n+1) => v i.val)
  refine ⟨L,fun a => ?_⟩
  have he (t : ℝ) :
      P (∑ i : Fin (n+1), (t^(i.val+1)*a i) • v i.val) =
        ∑ w, t^degree w • ((∏ j, a (w j)) • L w) := by
    rw [hL]
    simp only [prod_mul_distrib,prod_pow_eq_pow_sum,degree,smul_smul]
  simp_rw [he]
  exact extract_sum (bounded hd) _ _

private theorem lower (hd : 2 ≤ d) {w : Fin d → Fin (n+1)}
    (h : degree w = n+1) (j : Fin d) : (w j).val < n := by
  have hw : d+(w j).val ≤ degree w := by
    unfold degree
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,add_comm _ d]
    exact Nat.add_le_add_left (single_le_sum (f := fun i => (w i).val)
      (fun i _ => Nat.zero_le _) (mem_univ j)) _
  omega

theorem omit_last (h : Form d P) (hl : 2 ≤ d) (hd : d ≤ n+1) (v : ℕ → E) :
    extract ((n+1)^2) (n+1) (fun t => P (∑ i : Fin (n+1), t^(i.val+1) • v i.val)) =
      extract ((n+1)^2) (n+1) (fun t => P (∑ i : Fin n, t^(i.val+1) • v i.val)) := by
  obtain ⟨L,hL⟩ := weights h hd v
  let a : Fin (n+1) → ℝ := fun i => if i.val < n then 1 else 0
  have he (t : ℝ) :
      ∑ i : Fin (n+1), (t^(i.val+1)*a i) • v i.val = ∑ i : Fin n, t^(i.val+1) • v i.val := by
    rw [Fin.sum_univ_castSucc]
    simp [a]
  have h₁ := hL (fun _ => 1)
  have h₂ := hL a
  simp only [mul_one,prod_const_one,one_smul] at h₁
  simp_rw [he] at h₂
  rw [h₁,h₂]
  refine sum_congr rfl fun w hw => ?_
  rw [prod_eq_one (fun j _ => ite_eq_left (lower hl (mem_filter.mp hw).2 j)),one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
