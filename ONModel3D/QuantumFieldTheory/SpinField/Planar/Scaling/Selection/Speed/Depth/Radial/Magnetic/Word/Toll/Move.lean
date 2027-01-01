module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Forward

/-! The rapidly small one-step variation and a coarse moment on each side imply a unit increment in every fixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

variable [MeasurableSingletonClass A] {r : Letters A} {N : ℕ}

theorem displacement (hS : S ⊆ box N)
    (hv : Survey.Advances K (U i) (U (i+1)) s x k N ε)
    (hr : K.push q = r)
    (hu : Reads (entries q (K.support S)) U s i) (hp : ∀ y, 0 < entries q (K.support S) y)
    (hw : Reads (entries r S) U s (i+1)) (hz : ∀ y, 0 < entries r S y)
    (F : Kernel (↥S → A) I) :
    ∑ y, outcome q (advance K F) y * |coeff k (density (advance K F) U s i x y) -
      coeff k (density F U s (i+1) x y)| ≤ ε := by
  have he := (outcome_advance K q F).trans (congrArg (fun v => outcome v F) hr)
  refine le_trans ?_ (variation hS hv F)
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [← abs_of_nonneg (outcome_nonneg q (advance K F) y),← abs_mul,mul_sub,
    weighted hu hp,he,weighted hw hz]

theorem one_step (hS : S ⊆ box N)
    (hv : Survey.Advances K (U i) (U (i+1)) s x k N ε)
    (hr : K.push q = r)
    (hu : Reads (entries q (K.support S)) U s i) (hp : ∀ y, 0 < entries q (K.support S) y)
    (hw : Reads (entries r S) U s (i+1)) (hz : ∀ y, 0 < entries r S y)
    (h₁ : moment q (advance K F) U s i x k (2*p+1) ≤ M)
    (h₂ : moment r F U s (i+1) x k (2*p+1) ≤ M)
    (he : 0 ≤ ε) (hM : ε * (2^(2*p+1) * (M + M)) ≤ 1) :
    ∑ y, outcome q (advance K F) y * |coeff k (density (advance K F) U s i x y) -
      coeff k (density F U s (i+1) x y)|^(p+1) ≤ 1 := by
  let a y := coeff k (density (advance K F) U s i x y)
  let b y := coeff k (density F U s (i+1) x y)
  have hq := outcome_nonneg q (advance K F)
  have hh : ∑ y, outcome q (advance K F) y * |b y|^(2*p+1) ≤ M := by
    rw [outcome_advance,hr]
    exact h₂
  have ht := minus (a := a) hq h₁ hh
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (Shield.interpolate (s := univ) (fun y _ => hq y) (fun y => a y - b y) p).trans
    ((mul_le_mul (displacement hS hv hr hu hp hw hz F) ht
      (sum_nonneg fun y _ => mul_nonneg (hq y) (by positivity)) he).trans hM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
