module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Tail

/-! Homogeneity in the distinguished direction permits placing the marked column at the same powers as the field series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Actual.Update (Layers vary)
open Actual.Update.Power (centralMap center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s d n N k M : ℕ} {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

theorem forward_smul (z : Letters A) (d : ℕ) (H V : Layers A) (a : ℝ) :
    forward hc hq z d H (a • V) = a • forward hc hq z d H V := by
  change center z (increment hc hq d H (a • V)) = a • center z (increment hc hq d H V)
  rw [← map_smul,increment,increment,← map_smul]
  refine congrArg (center z) (congrArg Update.Field.increment ?_)
  funext i
  change vary hc hq i d (fun _ => H) (centralMap A m i (a • V)) =
    a • vary hc hq i d (fun _ => H) (centralMap A m i V)
  rw [map_smul,map_smul]

theorem marked_smul (d : ℕ) (w v : Pair A s) (a : ℝ) :
    direction hc hq hz s d (w,a • v) = a • direction hc hq hz s d (w,v) := by
  apply Prod.ext
  · exact forward_smul hc hq z d w.1 v.1 a
  exact slope_smul ((update_form hc hq hz s d).map
    (LinearMap.snd ℝ (Layers A) (Reverse.Row A s))) w v a

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shift {P : Input A s → Pair A s} (h : Form d P) (hd : d ≤ n+1)
    (u v : ℕ → Pair A s)
    (hp : ∀ w v (a : ℝ), P (w,a • v) = a • P (w,v)) :
    extract ((n+1)^2) (n+1) (fun t => P (curve u n t,curve v n t)) =
      extract ((n+1)^2) n (fun t => P (curve u n t,signal v n t)) := by
  let a : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => i.val+1) Fin.val
  let w : Fin n ⊕ Fin n → Input A s :=
    Sum.elim (fun i => (u i.val,0)) (fun i => (0,v i.val))
  have ha : ∀ i, a i ≤ n := by
    rintro (i|i)
    · exact i.isLt
    exact i.isLt.le
  obtain ⟨L,hL⟩ := h.expand w a
  let r (b : Fin d → Fin n ⊕ Fin n) := ∑ j, a (b j)
  have hr (b) : r b + 1 ≤ (n+1)^2 := by
    have hl : r b ≤ (n+1)*n := by
      refine (sum_le_sum (g := fun _ => n) (fun i _ => ha (b i))).trans ?_
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hd
    rw [sq,Nat.mul_add,Nat.mul_one]
    omega
  have he (t : ℝ) : (curve u n t,signal v n t) = ∑ i, t^a i • w i := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext <;> simp [a,w,curve,signal,Prod.fst_sum,Prod.snd_sum]
  have h₁ (t : ℝ) : P (curve u n t,signal v n t) = ∑ b, t^r b • L b := by
    rw [he,hL]
  have h₂ (t : ℝ) : P (curve u n t,curve v n t) = ∑ b, t^(r b+1) • L b := by
    have hv : curve v n t = t • signal v n t := Polynomial.curve_eq v n t
    rw [hv,hp,h₁,smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul,pow_succ']
  rw [funext h₂,funext h₁,extract_sum (r := fun b => r b+1) hr,
    extract_sum (r := r) (fun b => (Nat.le_succ _).trans (hr b))]
  simp only [Nat.succ.injEq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
