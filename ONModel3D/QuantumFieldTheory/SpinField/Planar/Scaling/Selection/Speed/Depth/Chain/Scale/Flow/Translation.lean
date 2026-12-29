module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Derivative

/-! A translation of the observed block lifts by one width at
each step. The signed drive transforms with the same lifted shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter
open Gain.Private (differential)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

private theorem child_translate (i j : Site) (d : ↥(box m)) :
    child m (i+j) d = width m • i + child m j d := by
  simp only [child,nsmul_add,add_assoc]

variable (K : Site → Word A m → Law A)

theorem push_translate (hK : ∀ i, K i = K 0) (P : Site → Law A) (n : ℕ) (i j : Site) :
    (Tree.push K)^[n] P (i+j) = (Tree.push K)^[n] (fun x => P ((width m)^n • i + x)) j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have h (d : ↥(box m)) :
        (Tree.push K)^[n] P (child m (i+j) d) =
          (Tree.push K)^[n] (fun x => P ((width m)^(n+1) • i + x)) (child m j d) := by
      rw [child_translate,ih (width m • i),← mul_nsmul,← pow_succ']
    simp only [Function.iterate_succ_apply',Tree.push,hK,h]

theorem drive_translate (hK : ∀ i, K i = K 0) (P : Site → Law A) (V : Site → A → ℝ)
    (n : ℕ) (i j : Site) :
    drive K P V n (i+j) =
      drive K (fun x => P ((width m)^n • i + x)) (fun x => V ((width m)^n • i + x)) n j := by
  induction n generalizing i j with
  | zero => simp [drive]
  | succ n ih =>
    have hp (d : ↥(box m)) :
        (Tree.push K)^[n] P (child m (i+j) d) =
          (Tree.push K)^[n] (fun x => P ((width m)^(n+1) • i + x)) (child m j d) := by
      rw [child_translate,push_translate K hK P n (width m • i),← mul_nsmul,← pow_succ']
    have hv (d : ↥(box m)) :
        drive K P V n (child m (i+j) d) =
          drive K (fun x => P ((width m)^(n+1) • i + x))
            (fun x => V ((width m)^(n+1) • i + x)) n (child m j d) := by
      rw [child_translate,ih (width m • i),← mul_nsmul,← pow_succ']
    funext a
    simp only [drive,hK,hp,hv]

theorem drive_add (P : Site → Law A) (V W : Site → A → ℝ) (n : ℕ) :
    drive K P (V+W) n = drive K P V n + drive K P W n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i a
    simp only [drive,ih,differential,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem drive_smul (P : Site → Law A) (V : Site → A → ℝ) (c : ℝ) (n : ℕ) :
    drive K P (c • V) n = c • drive K P V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i a
    simp only [drive,ih,differential,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
