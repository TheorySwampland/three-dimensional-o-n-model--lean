module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Source

/-! Collect a finite family of homogeneous samples, allowing an independent degree for each summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Pair Form extract)
open Actual.Jet (Field Law Graded point layers curve assemble assembled point_grade)
open Meet.Reading (positive Hilbert)
open Word.Arm (Sampling)
open scoped Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m s n d : ℕ} {κ : ℝ}
    {q : ℕ → Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    {Y V : X → Actual.Jet.Field q} {F D : X → Law A s}

open Meet.Weight (Coeff)

variable (u : ∀ i, Sampling X i)

include u in
theorem graded_sum {I E G : Type} [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    {P : E → G} (hp : Form d P) (hd : d ≤ n+1)
    (k : I → ℕ) (hk : ∀ i, k i ≤ n+1)
    (v : I → X → E) (hv : ∀ i, Graded (k i) (v i)) :
    Graded n (fun x => extract ((n+1)^2) n (fun t => P (∑ i, t^(k i) • v i x))) := by
  let B := Σ i : I, Fin (u (k i)).n
  let r (i : B) := k i.1
  let p (i : B) : Coeff X ℝ (r i) := (u (k i.1)).restore (Pi.single i.2 1)
  let V (i : B) := v i.1 ((u (k i.1)).point i.2)
  have hr (w : Fin d → B) : ∑ j, r (w j) ≤ (n+1)^2 := by
    refine (sum_le_sum (g := fun _ => n+1) (fun i _ => hk (w i).1)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hd
  have he (x : X) (t : ℝ) :
      ∑ i, t^(k i) • v i x = ∑ i : B, (t^r i * p i (fun _ => x)) • V i := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [← hv i (u (k i)) x,assemble,smul_sum]
    exact sum_congr rfl fun j _ => smul_smul _ _ _
  simp_rw [he]
  exact Actual.Jet.weighted hp V r p hr _

include u in
omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem graded_curves {P : Input A s → Pair A s} (hp : Form d P) (hd : d ≤ n+1)
    (y v : X → ℕ → Pair A s)
    (hy : ∀ i < n, Graded (i+1) (fun x => y x i))
    (hv : ∀ i < n, Graded i (fun x => v x i)) :
    Graded n (fun x => extract ((n+1)^2) n (fun t => P (curve (y x) n t,signal (v x) n t))) := by
  let k : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => i.val+1) Fin.val
  let w : Fin n ⊕ Fin n → X → Input A s :=
    Sum.elim (fun i x => (y x i.val,0)) (fun i x => (0,v x i.val))
  have hk : ∀ i, k i ≤ n+1 := by
    rintro (i|i)
    · exact Nat.succ_le_succ i.isLt.le
    exact i.isLt.le.trans (Nat.le_succ n)
  have hw : ∀ i, Graded (k i) (w i) := by
    rintro (i|i)
    · exact (hy i i.isLt).map (LinearMap.inl ℝ (Pair A s) (Pair A s))
    exact (hv i i.isLt).map (LinearMap.inr ℝ (Pair A s) (Pair A s))
  have he (x : X) (t : ℝ) : (curve (y x) n t,signal (v x) n t) =
      ∑ i, t^(k i) • w i x := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext <;> simp [k,w,curve,signal,Prod.fst_sum,Prod.snd_sum]
  simp_rw [he]
  exact graded_sum u hp hd k hk w hw

include u in
theorem graded_source (j : ℕ)
    (hy : ∀ i < n, Graded (i+1) (fun x => point hκ hq (Y x) (F x) j i))
    (hv : ∀ i < n, Graded i (fun x => point hκ hq (V x) (D x) j i)) :
    Graded n (fun x => source hc hκ hq (Y x) (F x) (V x) (D x) n j) := by
  refine Actual.Jet.Graded.sum (S := range n) (f := fun d x => term hc hκ hq
    (point hκ hq (Y x) (F x) j) (point hκ hq (V x) (D x) j) j n d) fun d hd => ?_
  exact graded_curves u (direction_form hc (positive (hq j) hκ)
    (positive (hq (j+1)) hκ) s (d+1)) (by have := mem_range.mp hd; omega) _ _ hy hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
