module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Daughter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Conditional
import Mathlib.Tactic.Positivity

/-! The moment estimate for the joint score uses the true fine
marginal and the same lower bounds as the trial redraw. No
factor counting the sites in the observed box is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine grid)

variable {Ω Θ A B : Type} [Fintype Ω] [Fintype Θ] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    {p : Letters A} {q : Letters B} {m R R' L L' k : ℕ} {i : Site}
    {J : Joint Ω Θ A B R' R} {F : ∀ j, Word A j → ℝ} {d D : ℝ}

variable {C E : Type} {s j l : ℕ} {κ T : ℝ} {W : Tape Ω Θ A B C E s m R}

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] in
theorem rate_upper (W : Tape Ω Θ A B C E s m R) (J : Joint Ω Θ A B R' R)
    (j l : ℕ) (t : Θ) (e : Draw.Task s R) (x : Ω) : W.rate J j l t e x ≤ 1 := by
  let g := W.key j l t e
  unfold Tape.rate Trace.conditional
  apply (div_le_one (Draw.mass_pos J.Q g x)).mpr
  simp only [Trace.mass,sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  next he =>
    have hy : g y = g x := congrArg Prod.fst he
    exact le_of_eq (ite_eq_left hy).symm
  split
  · exact (J.Q.positive y).le
  exact le_rfl

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] in
theorem fee_bound (hκ : 0 < κ) {t : Θ} {a : Cell R} {x : Ω}
    (hK : |W.logK (W.cell a x)| ≤ T) (hl : ∀ k, κ ≤ W.rate J j l t (k,a) x) :
    |W.fee J j l t a x| ≤ T + s * |log κ| := by
  refine (abs_sub _ _).trans (add_le_add hK ((abs_sum_le_sum_abs _ _).trans ?_))
  have hb (k : Fin s) : |log (W.rate J j l t (k,a) x)| ≤ |log κ| := by
    have hf := hl k
    rw [abs_of_nonpos (Real.log_nonpos (hκ.le.trans hf) (rate_upper ..))]
    exact (neg_le_neg (Real.log_le_log hκ hf)).trans (neg_le_abs _)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun k _ => hb k)

def budget (m s : ℕ) (D T κ : ℝ) :=
  (2*((box m).card*D + (T+s*|log κ|)))^2

theorem moment_of_presents (h : combine (8*R) m ≤ 8*R') (ha : Trial.Radius (width m) L' L)
    (hr : L ≤ R) (hw : W.Presents J p q F j l L' L κ T) (hκ : 0 < κ) (hT : 0 ≤ T)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hd : 0 < d) (hf : Decays p 2 d D F) (i : Site) (hi : i ∈ box (3*R+2*L)) (t : Θ) :
    J.Q.mean (fun x => |J.A t i x|^2) ≤ budget m s D T κ := by
  let a : Cell R := ⟨i,Critical.Cut.box_subset (by omega) hi⟩
  have hx := block_moment h ha hr hi hw.exact hh hp (by decide) hd hf
  have hy : Moment J.Q 2 (T + s * |log κ|) (W.fee J j l t a) :=
    Moment.uniform _ _ (by positivity) fun x =>
      fee_bound hκ (hw.bounded _) (fun k => hw.lower t a hi k x)
  have he : J.A t i = fun x => Tape.block J m F L' i x + W.fee J j l t a x :=
    funext (hw.reading t a hi)
  rw [he]
  exact (hx.add hy (by decide)).bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
