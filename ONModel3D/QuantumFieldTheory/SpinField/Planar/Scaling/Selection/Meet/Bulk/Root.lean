module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Channel

/-! The change of an extensive insertion at an interior site is
exactly the translated root change. Its support is contained in the
difference set of the local window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open UniqueCFT.Report Reference Fisher Finset
open scoped Classical

variable {A : Type} {U T V : Finset Site} (a d : A) (f : (↥U → A) → ℝ)

def term (z : Site) (x : Site → A) := f (U.restrict (shift z x))

def sumOn (T : Finset Site) (x : Site → A) := ∑ z ∈ T, term f z x

def root (x : Site → A) :=
  ∑ u ∈ U, change (toggle a d 0) (term f (-u)) x

theorem move (i : Site) (x : Site → A) :
    shift i (toggle a d i x) = toggle a d 0 (shift i x) := by
  funext j
  by_cases hj : j = 0
  · subst j
    rw [at_site]
    simp only [shift,add_zero,at_site]
  rw [away a d hj,shift,shift,away a d (show i+j ≠ i by simpa using hj)]

theorem center (i u : Site) (x : Site → A) :
    term f (i-u) x = term f (-u) (shift i x) := by
  unfold term
  refine congrArg f (funext fun v => ?_)
  change x (i-u+v.val) = x (i+(-u+v.val))
  rw [sub_eq_add_neg,add_assoc]

theorem root_eq (i : Site) (hi : ∀ u ∈ U, i-u ∈ T) (x : Site → A) :
    change (toggle a d i) (sumOn f T) x = root a d f (shift i x) := by
  let W := U.image (fun u => i-u)
  have hs : W ⊆ T := image_subset_iff.mpr hi
  rw [change,sumOn,sumOn,← sum_sub_distrib,← sum_subset hs]
  · unfold W
    rw [sum_image (show Set.InjOn (fun u => i-u) U from
      fun _ _ _ _ h => sub_right_inj.mp h)]
    unfold root
    exact sum_congr rfl fun u _ => by rw [center,center,move,change]
  intro z _ hz
  refine sub_eq_zero.mpr (congrArg f (funext fun u => ?_))
  exact (away a d (show z+u.val ≠ i from fun he =>
    hz (mem_image.mpr ⟨u,u.property,(sub_eq_iff_eq_add.mpr he.symm)⟩)) x).symm

theorem root_reads : Reads (offsets U) (root a d f) := by
  intro x y h
  refine sum_congr rfl fun u hu => ?_
  have he (v : ↥U) : x (-u + v.val) = y (-u + v.val) := by
    apply h
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨(v.val,u),mem_product.mpr ⟨v.property,hu⟩,
      by rw [sub_eq_add_neg,add_comm]⟩))
  unfold change term
  refine congrArg₂ (· - ·) (congrArg f (funext he)) (congrArg f (funext fun v => ?_))
  change toggle a d 0 x (-u+v.val) = toggle a d 0 y (-u+v.val)
  by_cases hv : -u+v.val = 0
  · have hh := he v
    rw [hv] at hh ⊢
    rw [at_site,at_site,hh]
  rw [away a d hv,away a d hv,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
