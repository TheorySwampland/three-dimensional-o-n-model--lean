module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Exchange
import Mathlib.Tactic.Abel

/-!
# One crossing leg in the difference orientation

For `xy-threshold/separation.md` (5), the left cluster has an excess of
positive labels. Follow its first positive label. A direct pairing within
the cluster removes two labels without changing the excess. A pairing
across the clusters gives a permitted reversal. Otherwise delete a bond
and continue. A singleton positive cluster is `large-charge/dipole.md` (3).
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation Bridge.Switch

variable {I E : Type}

/-- Left cluster `P - N`, right cluster `R - S`, the latter subtracted. -/
def clusters (P N R S : List I) : Charge I :=
  labels P / labels N / (labels R / labels S)

theorem clusters_cons (a : I) (P N R S : List I) :
    clusters (a::P) N R S = evaluation a * clusters P N R S := by
  rw [clusters, labels_cons, clusters, mul_div_assoc, mul_div_assoc]

theorem clusters_cancel (a : I) (P N R S U : List I)
    (h : labels N = evaluation a * labels U) :
    clusters (a::P) N R S = clusters P U R S := by
  rw [clusters, labels_cons, h, mul_div_mul_left_eq_div, clusters]

theorem clusters_at [DecidableEq I] {a : I} (P N R S : List I)
    (hn : a ∉ N) (hr : a ∉ R) :
    AtSite a (clusters P N R S) (multiplicity a P + multiplicity a S) := by
  intro z
  let w : I → Circle := Pi.mulSingle a z
  change labels P w / labels N w / (labels R w / labels S w) = _
  unfold w
  rw [labels_at, labels_at, labels_at, labels_at, multiplicity_zero hn,
    multiplicity_zero hr, zpow_zero, div_one, one_div, div_inv_eq_mul, zpow_add]

variable [Fintype I]

/-- A reversal costs at most the sum over the possible pairs of labels
meeting across the two clusters. Coincident labels are allowed. -/
theorem orient_crossing (l : List (I × I)) (P N R S : List I) (h : N.length < P.length) :
    orient l (clusters P N R S) ≤ exchanged P R (clusters P N R S) l := by
  classical
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction
      generalizing P N with
  | h l outer =>
    induction P generalizing N with
    | nil => simp at h
    | cons a P inner =>
      by_cases hr : a ∈ R
      · exact exchanged_contact _ _ _ _ hr
      by_cases hn : a ∈ N
      · obtain ⟨U,hu,he⟩ := remove_label a hn
        rw [clusters_cancel a P N R S U he, exchanged_cons]
        exact le_add_of_nonneg_of_le (legSum_nonneg fun _ _ => orient_nonneg _ _)
          (inner U (by simp only [List.length_cons] at h; omega))
      have hp := clusters_at P N R S hn hr
      have hq : (0 : ℝ) ≤ ((multiplicity a P + multiplicity a S : ℤ) : ℝ) := by
        rw [Int.cast_add]
        exact add_nonneg (multiplicity_nonneg _ _) (multiplicity_nonneg _ _)
      have ht := depart_exchanged_le P R l hp (by exact_mod_cast hq) hr
      rw [clusters_cons]
      apply le_of_mul_le_mul_left _
        (add_pos_of_nonneg_of_pos (degree_nonneg a l) (add_pos_of_pos_of_nonneg zero_lt_one hq))
      rw [← active_departure l hp]
      refine le_trans (depart_mono a l ?_) ht
      intro x w hw
      have hx := outer w hw (x::P) N h
      rwa [clusters_cons] at hx

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

variable [Fintype E] (g : Graph I E) {J : E → ℝ}

private theorem reversed_mass (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) (a c : I) :
    Mass g J (fun l => orient l (p*r) * orient l (reversePair (p/r) a c))
      (fourier g.charge J (p * evaluation c / evaluation a) *
        fourier g.charge J (r * evaluation a / evaluation c)) := by
  refine (Mass.fourier_product g hJ _ _).congr ?_
  intro l
  congr 2
  · charge_eq
  · unfold reversePair
    charge_eq

theorem fourier_crossing (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) (P N R S : List I)
    (h : p/r = clusters P N R S) (hn : N.length < P.length) :
    fourier g.charge J p * fourier g.charge J r ≤
      legSum P (fun a => legSum R (fun c =>
        fourier g.charge J (p * evaluation c / evaluation a) *
          fourier g.charge J (r * evaluation a / evaluation c))) := by
  have hm : Mass g J (fun l => legSum P (fun a => legSum R (fun c =>
      orient l (p*r) * orient l (reversePair (p/r) a c)))) _ :=
    mass_legSum P (fun a _ => mass_legSum R (fun c _ => reversed_mass g hJ p r a c))
  refine (Mass.fourier_product g hJ p r).mono hm hJ ?_
  intro l
  simp only [legSum_mul, h]
  exact mul_le_mul_of_nonneg_left (orient_crossing l P N R S hn) (orient_nonneg _ _)

/-- The designated positive leg at `a` may end at any negative label
in `T`. The background of the two physical sources is arbitrary. -/
theorem fourier_leg (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) (a : I) (L T : List I)
    (h : p / r = evaluation a * labels L / labels T) :
    fourier g.charge J p * fourier g.charge J r ≤
      legSum T (fun c => fourier g.charge J (p * evaluation c / evaluation a) *
        fourier g.charge J (r * evaluation a / evaluation c)) := by
  have he : p/r = clusters [a] [] T L := by
    rw [h, clusters, labels_cons, labels_nil, mul_one, div_one]
    charge_eq
  simpa only [legSum_cons, legSum_nil, add_zero] using
    fourier_crossing g hJ p r [a] [] T L he (by simp)

/-- With the second copy in the vacuum, the remaining Fourier
coefficient is at most one. -/
theorem fourier_separation (hJ : ∀ e, 0 ≤ J e) (P N R S : List I)
    (hn : N.length < P.length) :
    fourier g.charge J (clusters P N R S) ≤
      legSum P (fun a => legSum R (fun c => fourier g.charge J (evaluation a / evaluation c))) := by
  have h := fourier_crossing g hJ (clusters P N R S) 1 P N R S (div_one _) hn
  rw [fourier_one, mul_one] at h
  refine h.trans (legSum_mono fun _ _ => legSum_mono fun _ _ => ?_)
  rw [one_mul]
  exact mul_le_of_le_one_left (fourier_nonneg _ hJ _) (Current.fourier_le_one _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
