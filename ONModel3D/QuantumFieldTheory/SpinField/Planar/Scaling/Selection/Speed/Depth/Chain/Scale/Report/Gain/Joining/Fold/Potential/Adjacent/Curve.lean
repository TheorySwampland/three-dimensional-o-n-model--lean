module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Grade

/-! Track the degree of a sampling line under the finite detector change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract extract_sum recover)
open Perturb (line slope)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {m n d : ℕ} {f : ℝ → E} {P : E → F}

def Curve (n : ℕ) (f : ℝ → E) : Prop :=
  ∀ t, f t = ∑ k ∈ range (n+1), t^k • extract n k f

theorem Curve.entries (h : Curve n f) (t : ℝ) :
    f t = ∑ i : Fin (n+1), t^i.val • extract n i.val f := by
  rw [h t,← Fin.sum_univ_eq_sum_range]

theorem Curve.line (h : Form d P) (x v : E) (hd : d ≤ n) :
    Curve n (fun t => P (x+t • v)) := by
  obtain ⟨r,L,hr,hL⟩ := Perturb.line h x v
  exact recover (fun i => (hr i).trans hd) L hL

theorem Curve.map (h : Curve n f) (g : Form d P) (he : d*n ≤ m) :
    Curve m (fun t => P (f t)) := by
  let v (i : Fin (n+1)) := extract n i.val f
  obtain ⟨L,hL⟩ := g.expand v Fin.val
  let a (w : Fin d → Fin (n+1)) := ∑ i, (w i).val
  have ha (w : Fin d → Fin (n+1)) : a w ≤ m := by
    refine (sum_le_card_nsmul _ _ n (fun i _ => Nat.le_of_lt_succ (w i).isLt)).trans ?_
    simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using he
  refine recover ha L (fun t => ?_)
  rw [h.entries t]
  exact hL t

theorem Curve.scale (h : Curve n f) (c : ℝ) : Curve n (fun t => c • f t) := by
  intro t
  change c • f t = _
  rw [h t,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [extract,smul_sum]
  exact sum_congr rfl fun j _ => by rw [smul_comm c,smul_comm c]

theorem Curve.sum {I : Type} {T : Finset I} {g : I → ℝ → E}
    (h : ∀ i ∈ T, Curve n (g i)) : Curve n (fun t => ∑ i ∈ T, g i t) := by
  intro t
  simp only [Perturb.Pick.extract_total,smul_sum]
  rw [sum_comm (s := range (n+1))]
  exact sum_congr rfl fun i hi => h i hi t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
