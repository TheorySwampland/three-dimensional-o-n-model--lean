module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Orientation
import Mathlib.Tactic.Abel

/-! Transfer two weak external labels to a common receiving copy.
Only the receiving copy retains the weak labels. The auxiliary dipoles
and both copies are evaluated in the same weakened graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian NonGaussian.Bridge Arm Switch
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] (G : Graph I E) {J : E → ℝ}

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

private theorem mass_reversed (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) (a d b c : I) :
    Mass G J (fun l => orient l (p*r) * orient l (reversed (p/r) a d b c))
      (fourier G.charge J (p * (evaluation b * evaluation c) / (evaluation a * evaluation d)) *
        fourier G.charge J (r * (evaluation a * evaluation d) / (evaluation b * evaluation c))) := by
  refine (Mass.fourier_product G hJ _ _).congr ?_
  intro l
  congr 2
  · charge_eq
  unfold reversed reversePair
  charge_eq

theorem fourier_both (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) (a d : I) (L T : List I)
    (he : p/r = evaluation a * (labels (d::L) / labels T)) :
    fourier G.charge J p * fourier G.charge J r ≤
      both T (fun b c =>
        fourier G.charge J (p * (evaluation b * evaluation c) / (evaluation a * evaluation d)) *
        fourier G.charge J (r * (evaluation a * evaluation d) / (evaluation b * evaluation c))) := by
  have hm : Mass G J (fun l => both T (fun b c =>
      orient l (p*r) * orient l (reversed (p/r) a d b c))) _ :=
    mass_cut T (fun b U => mass_legSum U (fun c _ => mass_reversed G hJ p r a d b c))
  refine (Mass.fourier_product G hJ p r).mono hm hJ ?_
  intro l
  simp only [← both_mul, he]
  exact mul_le_mul_of_nonneg_left (orient_both l a d L T) (orient_nonneg _ _)

def source (X Y W N : List I) (y v : I) :=
  (labels X / labels Y)^2 * labels W / (labels N * (evaluation y * evaluation v))

def receiver (X U : List I) (y v b c : I) :=
  labels X * (evaluation b * evaluation c) / (labels U * (evaluation y * evaluation v))

omit [Fintype I] in
theorem labels_join (L T : List I) : labels (L++T) = labels L * labels T := by
  simp [labels]

/-- The first list X labels the positive double insertions. U consists
of the corresponding auxiliary points. W and N allow an extra positive
and negative endpoint for the second time experiment. -/
theorem exchange (q : I → ℝ) (X Y U W N : List I) (y v : I) :
    fourier G.charge (G.weaken q) (source X Y W N y v) *
      fourier G.charge (G.weaken q) (labels X / labels U) ≤
        both (X++U++W) fun b c =>
          fourier G.charge (G.weaken q) (source X Y W N b c) *
          fourier G.charge (G.weaken q) (receiver X U y v b c) := by
  let p := source X Y W N y v
  let r := labels X / labels U
  have h := fourier_both G (G.weaken_nonneg q) p⁻¹ r⁻¹ y v (Y++Y++N) (X++U++W) (by
    unfold p r source
    simp only [labels_cons, labels_join]
    charge_eq)
  rw [Current.fourier_inv, Current.fourier_inv] at h
  refine h.trans_eq ?_
  unfold both
  refine Dipole.Label.cut_congr fun b T _ => legSum_congr fun c _ => ?_
  dsimp only
  rw [← Current.fourier_inv G.charge (G.weaken q) (source X Y W N b c),
    ← Current.fourier_inv G.charge (G.weaken q) (receiver X U y v b c)]
  congr 2
  · unfold p source
    charge_eq
  unfold r receiver
  charge_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
