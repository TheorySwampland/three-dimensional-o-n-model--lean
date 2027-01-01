module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Scale

/-! Both arguments of the marked update use the same polynomial truncation and the same finite family of coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical
open Actual.Polynomial (degree limits short mask pad)

variable {A : Type} {s d N n M k D : ℕ}
    {P : Input A s → Pair A s} (u v : ℕ → Pair A s)

def joint (N : ℕ) (t : ℝ) : Input A s := (curve u N t,curve v N t)

theorem joint_pad (hn : n ≤ N) (t : ℝ) :
    joint u v n t = ∑ i : Fin N, (t^(i.val+1)*mask n i) • (u i.val,v i.val) := by
  rw [joint,pad u hn,pad v hn]
  apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]

theorem common (hp : Form d P) (N : ℕ) :
    ∃ U : (Fin d → Fin N) → Pair A s, ∀ n ≤ N, ∀ t : ℝ,
      P (joint u v n t) = ∑ w, t^degree w • ((∏ j, mask n (w j)) • U w) := by
  obtain ⟨U,hU⟩ := hp (fun i : Fin N => (u i.val,v i.val))
  refine ⟨U,fun n hn t => ?_⟩
  rw [joint_pad u v hn,hU]
  simp only [degree,prod_mul_distrib,prod_pow_eq_pow_sum,smul_smul]

theorem low (hp : Form (d+2) P) (hM : (d+2)*N ≤ M) (hn : n ≤ N) (hd : d < n) :
    extract M (n+1) (fun t => P (joint u v N t)) =
      extract ((n+1)^2) (n+1) (fun t => P (joint u v n t)) := by
  have hl : d+2 ≤ n+1 := by omega
  obtain ⟨U,hU⟩ := common u v hp N
  have hw (w : Fin (d+2) → Fin N) : degree w ≤ M := (limits w).2.trans hM
  have hshort : extract M (n+1) (fun t => P (joint u v N t)) =
      extract M (n+1) (fun t => P (joint u v n t)) := by
    simp_rw [hU N le_rfl,hU n hn]
    rw [extract_sum hw,extract_sum hw]
    refine sum_congr rfl fun w h => ?_
    have hr : ∀ i, (w i).val < n := short w (mem_filter.mp h).2
    simp only [mask,hr,Fin.isLt,ite_true]
  rw [hshort]
  obtain ⟨W,hW⟩ := common u v hp n
  have h₁ (w : Fin (d+2) → Fin n) : degree w ≤ M :=
    (limits w).2.trans ((Nat.mul_le_mul_left _ hn).trans hM)
  have h₂ (w : Fin (d+2) → Fin n) : degree w ≤ (n+1)^2 :=
    (limits w).2.trans (by rw [sq]; exact Nat.mul_le_mul hl (Nat.le_succ _))
  simp_rw [hW n le_rfl]
  rw [extract_sum h₁,extract_sum h₂]

theorem vanish (hp : Form d P) (hM : d*N ≤ M) (hk : k < d) :
    extract M k (fun t => P (joint u v N t)) = 0 := by
  obtain ⟨U,hU⟩ := common u v hp N
  have hr (w : Fin d → Fin N) : degree w ≤ M := (limits w).2.trans hM
  simp_rw [hU N le_rfl]
  rw [extract_sum hr]
  refine sum_eq_zero fun w hw => ?_
  have := (mem_filter.mp hw).2
  have := (limits w).1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
