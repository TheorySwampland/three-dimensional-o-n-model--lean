module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! A finite ordered sample can use a different private rule at each layer.
Retain complete child boxes in the interval and ignore all later rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω T B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {σ : Ω}

open Recovery.Letter (Word)
open Recovery.Layer.Band (Tree)
open Tree (extent combine group)
open Carrier.Balance (batch weave)

variable [Fintype B] {m i k N : ℕ} {H : ℕ → Site → Word B m → Law B}
    {L : ℕ → ℕ} {Y : ℕ → (∀ i, A i) → Site → B}

def spatial (H : ℕ → Site → Word B m → Law B) (i : ℕ) :
    ∀ k : ℕ, Site → Word B (extent m k) → Law B
  | 0 => H i
  | k+1 => Tree.merge (spatial H i k) (H (i+k+1))

def update (H : ℕ → Site → Word B m → Law B) (i k : ℕ)
    (x : Word (Word B (extent m k)) N) :=
  Law.array fun z => spatial H i k z.val (x z)

def layer (Y : ℕ → (∀ i, A i) → Site → B) (i N : ℕ) (w : (∀ i, A i)) : Word B N :=
  (box N).restrict (Y i w)

def panel (H : ℕ → Site → Word B m → Law B) (Y : ℕ → (∀ i, A i) → Site → B) (i N : ℕ)
    (w : (∀ i, A i)) (z : ↥(box N)) :=
  H i z.val (group B N m (layer Y i (combine N m) w) z)

def Present (K : Ordered I A Ω) (H : ℕ → Site → Word B m → Law B) (Y : ℕ → (∀ i, A i) → Site → B)
    (L : ℕ → ℕ) (i N : ℕ) :=
  Nonempty (Row K (L i) (layer Y (i+1) N) (panel H Y i N))

def Covered (K : Ordered I A Ω) (H : ℕ → Site → Word B m → Law B) (Y : ℕ → (∀ i, A i) → Site → B)
    (L : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → Prop
  | 0, N => Present K H Y L i N
  | k+1, N => Covered K H Y L i k (combine N m) ∧ Present K H Y L (i+k+1) N

theorem predict_row [Fintype T] [d : DecidableEq T] {l : ℕ}
    {F : (∀ i, A i) → T → B} {P : (∀ i, A i) → T → Law B} (a : Row K l F P)
    (σ : Ω) (f : (∀ i, A i) → (T → B) → ℝ)
    (hf : ∀ x z, Earlier K l x z → f x = f z) :
    (K.law σ).mean (fun w => f w (F w)) =
      (K.law σ).mean (fun w => (Law.array (P w)).mean (f w)) := by
  have he : d = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases he
  exact row_predict a σ f hf

set_option maxHeartbeats 600000 in
theorem predict (h : Covered K H Y L i k N) (hl : Monotone L) (σ : Ω)
    (f : (∀ i, A i) → Word B N → ℝ) (hf : ∀ x y, Earlier K (L i) x y → f x = f y) :
    (K.law σ).mean (fun w => f w (layer Y (i+k+1) N w)) =
      (K.law σ).mean (fun w =>
        (update H i k (group B N (extent m k)
          (layer Y i (combine N (extent m k)) w))).mean (f w)) := by
  induction k generalizing N with
  | zero =>
    obtain ⟨h⟩ := (show Present K H Y L i N from h)
    exact predict_row h σ f hf
  | succ k ih =>
    obtain ⟨h₀,⟨h₁⟩⟩ := (show Covered K H Y L i k (combine N m) ∧
      Present K H Y L (i+k+1) N from h)
    let F (w : (∀ i, A i)) (z : Word B (combine N m)) :=
      (Tree.transition (N := N) (H (i+k+1)) z).mean (f w)
    have hF (x y : (∀ i, A i)) (he : Earlier K (L i) x y) : F x = F y := by
      unfold F
      rw [hf x y he]
    refine (predict_row h₁ σ f (fun x y he => hf x y fun j hj =>
      he j (lt_of_lt_of_le hj (hl (by omega : i ≤ i+k+1))))).trans ?_
    refine (ih h₀ F hF).trans ?_
    refine congrArg (K.law σ).mean (funext fun w => ?_)
    have ht := Tree.transition_merge (N := N) (spatial H i k)
      (H (i+k+1)) (Y i w)
    have hx := ((congrArg (fun p => p.mean (f w)) ht).trans (Law.bind_mean _ _ _)).symm
    exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
