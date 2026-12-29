module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Definition

/-! Left-to-right prices with all boundary points assigned to the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {S : Finset Sweep.Site → ℝ} {X a b d : ℝ} {f g : ℝ → ℝ}

def slice (X : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :=
  active X f g ∩ {z | z.re ∈ Ioc a b}

def cut (f g : ℝ → ℝ) (a : ℝ) : Set ℂ :=
  {z | z.re ≤ a ∧ z.im ≤ g z.re} ∪ {z | a < z.re ∧ z.im < f z.re}

def face (f g : ℝ → ℝ) (a x : ℝ) := if x ≤ a then g x else f x

def bill (S : Finset Sweep.Site → ℝ) (X : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :=
  fee S (window X) (slice X f g a b) (cut f g a)

theorem window_slice (hX : 0 < X) (hf : Measurable f) (hg : Measurable g) (a b : ℝ) :
    Sweep.Window (slice X f g a b) :=
  ⟨(window_active hX hf hg).measurable.inter
    (measurableSet_Ioc.preimage Complex.continuous_re.measurable),
    (window_active hX hf hg).bounded.subset inter_subset_left⟩

theorem isCut (hf : Measurable f) (hg : Measurable g) (a : ℝ) :
    Cut (face f g a) (cut f g a) := by
  have hr := Complex.continuous_re.measurable
  have hi := Complex.continuous_im.measurable
  refine ⟨((measurableSet_le hr measurable_const).inter (measurableSet_le hi (hg.comp hr))).union
    ((measurableSet_lt measurable_const hr).inter (measurableSet_lt hi (hf.comp hr))), ?_, ?_⟩
  · intro z hz
    by_cases h : z.re ≤ a
    · exact .inl ⟨h, (show z.im < g z.re by simpa [face,h] using hz).le⟩
    exact .inr ⟨lt_of_not_ge h, by simpa [face,h] using hz⟩
  rintro z (⟨h,hz⟩ | ⟨h,hz⟩)
  · simpa [face,h] using hz
  simpa [face,not_le.mpr h] using hz.le

private theorem slice_sub : slice X f g a b ⊆ window X := fun _ h => h.1.1

theorem split (S : Finset Sweep.Site → ℝ) (ho : ∀ x ∈ Icc 0 X, f x ≤ g x) (h : a ≤ d) (h' : d ≤ b) :
    bill S X f g a b = bill S X f g a d + bill S X f g d b := by
  have hu : slice X f g a b = slice X f g a d ∪ slice X f g d b := by
    ext z
    simp only [slice,mem_inter_iff,mem_union,mem_ofPred_eq,mem_Ioc]
    grind
  have hd : Disjoint (slice X f g a d) (slice X f g d b) :=
    disjoint_left.mpr fun z hz hy => (not_lt.mpr hz.2.2) hy.2.1
  have he : cut f g a \ slice X f g d b = cut f g a := by
    ext z
    simp only [cut,slice,active,mem_union,mem_sdiff,mem_inter_iff,mem_ofPred_eq,mem_Icc,mem_Ioc]
    grind
  unfold bill
  rw [hu,divide S slice_sub slice_sub hd,he,fee_eq S _ _ (cut f g a ∪ slice X f g a d),
    fee_eq S _ _ (cut f g d)]
  congr 3 <;> ext z <;>
    simp only [cut,slice,active,mem_union,mem_sdiff,mem_inter_iff,mem_ofPred_eq,mem_Icc,mem_Ioc] <;>
    by_cases hz : z ∈ window X
  all_goals simp [hz]
  all_goals have hh := ho z.re ⟨hz.1.1.le,hz.1.2.le⟩; grind

theorem bill_eq (S : Finset Sweep.Site → ℝ) (ho : ∀ x ∈ Icc 0 X, f x ≤ g x) :
    bill S X f g 0 X = Arm.Buffer.price S (active X f g) (lower X f) (upper X g) := by
  have he : slice X f g 0 X = active X f g :=
    inter_eq_self_of_subset_left (fun _ hz => ⟨hz.1.1.1,hz.1.1.2.le⟩)
  rw [bill,he,fee_eq]
  have hx {z : ℂ} (hz : z ∈ window X) := ho z.re ⟨hz.1.1.le,hz.1.2.le⟩
  congr 1 <;> ext z <;>
    simp only [cut,active,lower,upper,mem_union,mem_sdiff,mem_inter_iff,mem_ofPred_eq,mem_Icc] <;>
    by_cases hz : z ∈ window X
  all_goals simp [hz]
  all_goals have hh := hx hz; have hp := hz.1.1; grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end
