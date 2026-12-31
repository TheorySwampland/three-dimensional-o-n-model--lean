module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the two vertical signs simultaneously so the original interval can be enlarged on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

open UniqueCFT.Entropy.Pulse (planeNet_local planeNet_monotone)

variable {u l b a : ℝ} {f g : ℝ → ℝ} {S T : Set ℝ} {i n : ℕ}

theorem Switch.neg (d : Switch l b f g) : Switch l (-b) (-f) (-g) :=
  ⟨fun x hx => congrArg Neg.neg (d.1 x hx),fun x hx h => congrArg Neg.neg (d.2 x hx h)⟩

def toll (G : Ground H) (P Z : Set ℂ) (f : ℝ → ℝ) :=
  fare G (front P f) (front P (-f)) Z

theorem toll_step (N : Network G) (d : Exterior P Z u) (hl : 0 < l) (hb : |b| ≤ 8*u*l)
    (h₀ : 0 ≤ f) (hfg : f ≤ g) (hf : Priced u f) (hg : Priced u g)
    (hs : Switch l b f g) (ht : Local G (8*u) h) :
    toll G P Z g ≤ toll G P Z f + 2 * ENNReal.ofReal (rate h) := by
  have hp : Priced u (-f) := fun x => by rw [Pi.neg_apply,abs_neg]; exact hf x
  have hq : Priced u (-g) := fun x => by rw [Pi.neg_apply,abs_neg]; exact hg x
  have hl₁ := ht _ _ hl _ _ _ (d.step hg hf hl hb hs.symm hfg)
  have hl₂ := ht _ _ hl _ _ _ (d.step hp hq hl (by rw [abs_neg]; exact hb) hs.neg
    (neg_le_neg hfg))
  have ham (F : ℝ → ℝ) := planeNet_local G.net G.locality (d.separate F)
  have ha {F F' : ℝ → ℝ} (he : F' ≤ F) :
      planeNet G.net (front P F) ≤ planeNet G.net (front P F') :=
    planeNet_monotone _ (front_anti he)
  have h₁ := ha hfg
  have h₂ := ha (neg_le_self h₀)
  have h₃ := ha (neg_le_neg hfg)
  unfold toll fare
  refine (chargeAt_subadditive N.unit (ham (-g)) (h₁.trans h₂) h₃).trans ?_
  refine (add_le_add ((chargeAt_subadditive N.unit (ham (-f)) h₁ h₂).trans
    (add_le_add hl₁ le_rfl)) hl₂).trans_eq ?_
  rw [two_mul]
  ac_rfl

def paint (f : ℝ → ℝ) (S : Set ℝ) : ℝ → ℝ := S.indicator f

theorem Stair.loss (hs : Stair a (2*u) f) (hu : 0 < u) (S : Set ℝ) :
    0 ≤ paint f S ∧ Priced u (paint f S) := by
  have hp (x : ℝ) : 0 ≤ f x := (by positivity : 0 ≤ 2*u*|x|).trans (hs.between x).1
  have h₀ : 0 ≤ paint f S := Set.indicator_nonneg (fun x _ => hp x)
  refine ⟨h₀,fun x => ?_⟩
  rw [abs_of_nonneg (h₀ x)]
  have ha : paint f S x ≤ f x := Set.indicator_le_self' (fun y _ => hp y) x
  exact ha.trans ((hs.between x).2.trans_eq (by ring))

theorem Stair.mono (hs : Stair a (2*u) f) (hu : 0 < u) (hst : S ⊆ T) :
    paint f S ≤ paint f T := by
  intro x
  by_cases hx : x ∈ S
  · rw [paint,paint,indicator_of_mem hx,indicator_of_mem (hst hx)]
  rw [paint,indicator_of_notMem hx]
  exact (hs.loss hu T).1 x

theorem paint_switch (f : ℝ → ℝ) (h : T = S ∪ Icc l (2*l))
    (hb : ∀ x ∈ buffer l, x ∉ Icc l (2*l) → paint f S x = b) :
    Switch l b (paint f S) (paint f T) := by
  refine ⟨?_,hb⟩
  intro x hx
  by_cases hs : x ∈ S
  · subst T
    simp only [paint,indicator_of_mem hs,indicator_of_mem (mem_union_left _ hs)]
  subst T
  exact (indicator_of_notMem hs f).trans (indicator_of_notMem
    (show x ∉ S ∪ Icc l (2*l) from fun h => h.elim hs hx) f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
