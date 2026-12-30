module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Linear

/-! The finite adjoint propagates a test through successive conditional
predictions. A sum against these tests solves the reverse equation
exactly, with zero terminal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical

section

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

def along (P : ℕ → Module.End ℝ F) (j : ℕ) : ℕ → Module.End ℝ F
  | 0 => LinearMap.id
  | k+1 => (P (j+k)).comp (along P j k)

theorem along_succ (P : ℕ → Module.End ℝ F) (j l : ℕ) (v : F) :
    along P j (l+1) v = along P (j+1) l (P j v) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [along,LinearMap.comp_apply,ih,along,LinearMap.comp_apply,
      show j+1+l = j+(l+1) by omega]

def backward (P : ℕ → Module.End ℝ F) (S : ℕ → F →ₗ[ℝ] ℝ) (n j : ℕ) : F →ₗ[ℝ] ℝ :=
  ∑ i ∈ range (n-j), (S (j+i)).comp (along P j i)

theorem backward_apply (P : ℕ → Module.End ℝ F) (S : ℕ → F →ₗ[ℝ] ℝ) (n j : ℕ) (v : F) :
    backward P S n j v = ∑ i ∈ range (n-j), S (j+i) (along P j i v) := by
  simp only [backward,LinearMap.sum_apply,LinearMap.comp_apply]

theorem backward_terminal (P : ℕ → Module.End ℝ F) (S : ℕ → F →ₗ[ℝ] ℝ) (n : ℕ) :
    backward P S n n = 0 := by rw [backward,Nat.sub_self,sum_range_zero]

theorem backward_step (P : ℕ → Module.End ℝ F) (S : ℕ → F →ₗ[ℝ] ℝ) {j n : ℕ}
    (hj : j < n) (v : F) :
    backward P S n j v = S j v+backward P S n (j+1) (P j v) := by
  rw [backward_apply,backward_apply,show n-j = n-(j+1)+1 by omega,sum_range_succ',add_comm]
  refine congrArg (S j v + ·) (sum_congr rfl fun i _ => ?_)
  rw [along_succ,show j+(i+1) = j+1+i by omega]

theorem backward_add (P : ℕ → Module.End ℝ F) (S U : ℕ → F →ₗ[ℝ] ℝ) (n j : ℕ) :
    backward P (S+U) n j = backward P S n j+backward P U n j := by
  ext v
  simp only [LinearMap.add_apply,backward_apply,Pi.add_apply,sum_add_distrib]

theorem backward_zero (P : ℕ → Module.End ℝ F) (S : ℕ → F →ₗ[ℝ] ℝ) (v : F)
    (hp : ∀ j, P j v = v) (hs : ∀ j, S j v = 0) (n j : ℕ) :
    backward P S n j v = 0 := by
  have h (i : ℕ) : along P j i v = v := by
    induction i with
    | zero => rfl
    | succ i ih => rw [along,LinearMap.comp_apply,ih,hp]
  rw [backward_apply]
  exact sum_eq_zero fun i _ => by rw [h,hs]

end

abbrev Test (A : Type) (s : ℕ) := Word A s → ℝ
abbrev Row (A : Type) (s : ℕ) := Test A s →ₗ[ℝ] ℝ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

def lift (h : N ≤ s) : Test A N →ₗ[ℝ] Test A s where
  toFun f x := f (project (Critical.Cut.box_subset h) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def predict (s j : ℕ) : Module.End ℝ (Test A s) where
  toFun := Variation.predict (positive (hq j) hκ) (Critical.Cut.box_subset (Tree.le_combine s r))
    (Meet.Terminal.support hc s)
  map_add' _ _ := funext fun _ => Law.mean_add _ _ _
  map_smul' _ _ := funext fun _ => Law.mean_const_mul _ _ _

theorem predict_one (s j : ℕ) : predict hc hκ hq s j 1 = 1 :=
  funext fun _ => Law.mean_const _ 1

theorem along_lift (j : ℕ) (h : N ≤ s) (f : Test A N) (l : ℕ) :
    along (predict hc hκ hq s) j l (lift h f) =
      Spatial.clipped hc hκ (fun i => hq (j+i)) h f l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [along,LinearMap.comp_apply,ih]
    rfl

/-- Local energy contribution of a canonical potential. -/
def feedback (s : ℕ) (Y : ∀ j, Hilbert (q j)) (j : ℕ) : Row A s where
  toFun f := pairing hc (positive (hq j) hκ) s f (energy (canon (positive (hq j) hκ) (Y j))
    (Tree.combine s r))
  map_add' f g := by
    rw [← sub_neg_eq_add,Feedback.pairing_sub,← neg_one_smul ℝ g,
      Feedback.pairing_smul,neg_one_mul,sub_neg_eq_add]
  map_smul' c f := Feedback.pairing_smul hc _ s f c _

theorem feedback_apply (s : ℕ) (Y : ∀ j, Hilbert (q j)) (j : ℕ) (f : Test A s) :
    feedback hc hκ hq s Y j f =
      pairing hc (positive (hq j) hκ) s f (energy (canon (positive (hq j) hκ) (Y j))
        (Tree.combine s r)) := rfl

theorem feedback_one (s : ℕ) (Y : ∀ j, Hilbert (q j)) (j : ℕ) :
    feedback hc hκ hq s Y j 1 = 0 := by
  rw [feedback_apply]
  exact Feedback.pairing_const hc (positive (hq j) hκ) s 1 _

theorem on_word (S : ℕ → Row A s) (n j : ℕ) (h : N ≤ s) (f : Test A N) :
    backward (predict hc hκ hq s) S n j (lift h f) =
      ∑ i ∈ range (n-j), S (j+i) (Spatial.clipped hc hκ (fun t => hq (j+t)) h f i) := by
  rw [backward_apply]
  simp only [along_lift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
