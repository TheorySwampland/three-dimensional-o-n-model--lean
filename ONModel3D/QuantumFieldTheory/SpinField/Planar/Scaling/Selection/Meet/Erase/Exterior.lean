module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer an exterior correlation estimate to the output of the
actual iterated channel. Erasure costs only the number of protected
input sites times a geometric factor in the tree depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Reference Reading Reading.Orbit UniqueCFT.Report Finset
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {δ ε : ℝ}

theorem size_factor (p : Law Ω) {f g : Ω → ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, |f x| ≤ δ * g x) : size p f ≤ δ * size p g := by
  refine (size_le p f (fun x => δ * g x) h).trans_eq ?_
  apply (sq_eq_sq₀ (size_nonneg _ _) (mul_nonneg hδ (size_nonneg _ _))).mp
  rw [size_sq,mul_pow,size_sq]
  simp only [mul_pow,Law.mean_const_mul]

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {J : Finset I}
    {T : (I → A) → Law Γ} {p : Law (I → A)} {f : (I → A) → ℝ}

theorem transfer_bound (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (ho : ∀ y, LogOscillation J (fun x => (T x).mass y) δ)
    (he : ∀ G, Reads Jᶜ G → |p.mean (fun x => f x * G x)| ≤ ε * size p f * size p G)
    (g : Γ → ℝ) :
    |p.mean (fun x => (T x).mean g * f x)| ≤
      (Real.exp δ - 1 + ε) * size p f * size (p.bind T) g := by
  obtain ⟨G,hr,hg,hu⟩ := envelope hδ ho g
  have hp := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hδ)
  have h₁ := (size_factor p (f := fun x => (T x).mean g - G x) hp hu).trans
    (mul_le_mul_of_nonneg_left (absolute_norm p T g) hp)
  have h₂ := (size_le p G _ hg).trans (absolute_norm p T g)
  have hf := size_nonneg p f
  have ha := (paired p (fun x => (T x).mean g - G x) f).trans
    (mul_le_mul_of_nonneg_right h₁ hf)
  have hb := (he G hr).trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hε hf))
  have hform : p.mean (fun x => (T x).mean g * f x) =
      p.mean (fun x => ((T x).mean g - G x) * f x) + p.mean (fun x => f x * G x) := by
    rw [← Law.mean_add]
    exact congrArg p.mean (funext fun _ => by ring)
  rw [hform]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

variable {b : ℕ} {K : Channel b A} {S V : Finset Site} {κ : ℝ} {n : ℕ}

theorem Private.expanded (h : Private K) (hf : Floor K κ) (hk : 0 < κ) (hu : κ < 1)
    (hs : inputs K S n ⊆ V) :
    Influence (Erase.expanded hs) (fun _ => (1-κ)^n * κ⁻¹) := by
  intro i x y hxy z
  by_cases hi : i.val ∈ inputs K S n
  · let j : ↥(inputs K S n) := ⟨i.val,hi⟩
    refine h.influence hf hk S n j (Reading.project hs x) (Reading.project hs y) ?_ z
    intro k hn
    exact hxy ⟨k.val,hs k.property⟩ (fun e => hn (Subtype.ext (congrArg (fun u : ↥V => u.val) e)))
  have he : Reading.project hs x = Reading.project hs y := by
    funext j
    refine hxy ⟨j.val,hs j.property⟩ fun e => ?_
    exact hi ((congrArg Subtype.val e : j.val = i.val) ▸ j.property)
  rw [Erase.expanded,Erase.expanded,he,sub_self]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.le) _) (inv_nonneg.mpr hk.le)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} (hk : K.push q = q)

theorem output_size (hs : inputs K S n ⊆ V) (g : (↥S → A) → ℝ) :
    size ((marginal hk V).bind (expanded hs)) g = size (marginal hk S) g := by
  rw [size,size,Law.bind_mean,push]

theorem exterior (h : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ < 1)
    (hs : inputs K S n ⊆ V) (J : Finset (↥V)) (a : (↥V → A) → ℝ)
    (hε : 0 ≤ ε) (he : ∀ G, Reads Jᶜ G →
      |(marginal hk V).mean (fun x => a x * G x)| ≤
        ε * size (marginal hk V) a * size (marginal hk V) G)
    (g : (↥S → A) → ℝ) :
    |(marginal hk S).mean (fun y => g y * (source hk).average S y
      ((step hk ^ (n+1)) ((Hilbert.tests q).expand V a)))| ≤
      (Real.exp (J.card * ((1-κ)^n * κ⁻¹)) - 1 + ε) *
        size (marginal hk V) a * size (marginal hk S) g := by
  rw [joint hk hs,← output_size hk hs]
  have hz := sub_pos.mpr hu
  have hd : 0 ≤ J.card * ((1-κ)^n * κ⁻¹) := by positivity
  have ho := (h.expanded hf hκ hu hs).constant J
  exact transfer_bound (I := ↥V) (A := A) (Γ := ↥S → A) (p := marginal hk V)
    (J := J) (f := a) (T := expanded hs) hd hε ho he g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
