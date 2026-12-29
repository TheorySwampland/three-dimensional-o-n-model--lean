module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Slice

/-! A local box reaches the two smooth parts of the cut on either side of the jump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {X a d p : ℝ} {f g : ℝ → ℝ}

structure Patch (X a d : ℝ) : Prop where
  pos : 0 < d
  left : d ≤ a
  right : a + 2*d ≤ X

def centre (f : ℝ → ℝ) (a d : ℝ) : ℂ := ⟨a+d/2, f (a+d/2)⟩

theorem Patch.whole (h : Patch X a d) {x : ℝ} (hx : |x-(a+d/2)| ≤ 3*d/4 + 1/32*d) :
    x ∈ Ioo 0 X := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> linarith only [h₁,h₂,h.pos,h.left,h.right]

theorem Patch.frame (h : Patch X a d) (hf : Smooth X f) (hg : Smooth X g)
    (ho : ∀ x ∈ Icc 0 X, f x ≤ g x)
    (ht : ∀ x ∈ Icc a (a+d), g x-f x ≤ d/2) :
    Frame .curved 10000 (1/32) (centre f a d) (3*d/4) d (face f g a) := by
  have hd := h.pos
  have hl := h.left
  have hr := h.right
  have hle : d ≤ X := by linarith
  refine ⟨hd,by linarith,by linarith,?_,?_,?_⟩
  · intro x hx
    have hx' := Ioo_subset_Icc_self (h.whole hx)
    have hv : a+d/2 ∈ Icc 0 X := by constructor <;> linarith
    change |face f g a x - f (a+d/2)| ≤ d
    have hh : |x-(a+d/2)| ≤ d := by
      simp only [centre] at hx
      linarith only [hx,hd]
    unfold face
    split
    · have he := hg.slope hv hx'
      have ht' := ht (a+d/2) ⟨by linarith,by linarith⟩
      apply (abs_sub_le _ (g (a+d/2)) _).trans
      rw [abs_of_nonneg (sub_nonneg.mpr (ho _ hv))]
      linarith only [he,ht',hh,hd]
    linarith only [hf.slope hv hx',hh,hd]
  · change Regular .curved 10000 d (1/32*d) _ (a+d/2-3*d/4)
    refine hg.regular hd hle ?_ _ ?_
    · intro t ht
      constructor <;> linarith only [ht.1,ht.2,hd,hl,hr]
    intro t ht
    simp only [face, show a+d/2-3*d/4+t ≤ a by linarith only [ht.2,hd], ↓reduceIte]
  change Regular .curved 10000 d (1/32*d) _ (a+d/2+3*d/4)
  refine hf.regular hd hle ?_ _ ?_
  · intro t ht
    constructor <;> linarith only [ht.1,ht.2,hd,hl,hr]
  intro t ht
  simp only [face, show ¬a+d/2+3*d/4+t ≤ a by linarith only [ht.1,hd], ↓reduceIte]

theorem test (hX : 0 < X) (hf : Smooth X f) (hg : Smooth X g)
    (ht : ∀ x ∈ Icc a (a+d), g x-f x ≤ p*d) :
    Test (1/32) p (centre f a d) (3*d/4) d (face f g a) (slice X f g a (a+d)) := by
  refine ⟨window_slice hX hf.measurable hg.measurable ..,?_⟩
  intro z hz
  obtain ⟨⟨_,h₁,h₂⟩,h₃,h₄⟩ := hz
  constructor
  · change |z.re - (a+d/2)| ≤ _
    exact abs_le.mpr (by constructor <;> linarith only [h₃,h₄])
  simp only [face,not_le.mpr h₃,↓reduceIte,abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact (sub_le_sub h₂ le_rfl).trans (ht _ ⟨h₃.le,h₄⟩)

theorem Patch.cover (h : Patch X a d) (hf : Smooth X f) :
    box (centre f a d) (3*d/4) (2*d) ⊆ window X := by
  intro z hz
  have hx := h.whole (x := z.re) (hz.1.le.trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) h.pos.le)))
  refine ⟨hx,?_⟩
  have hc : a+d/2 ∈ Icc 0 X := by
    constructor <;> linarith only [h.pos,h.left,h.right]
  have hv : |z.im - f (a+d/2)| < 2*d := hz.2
  linarith only [abs_sub_abs_le_abs_sub z.im (f (a+d/2)),hv,hf.height _ hc,h.left,h.right,h.pos]

theorem Patch.localize_fee {S : Finset Sweep.Site → ℝ}
    (h : Patch X a d) (hs : Submodular S) (he : ExteriorMonotone S)
    (hX : 0 < X) (hf : Smooth X f) (hg : Smooth X g)
    (ho : ∀ x ∈ Icc 0 X, f x ≤ g x)
    (ht : ∀ x ∈ Icc a (a+d), g x-f x ≤ p*d) (hp : p ≤ 1/2) :
    bill S X f g a (a+d) ≤ fee S (box (centre f a d) (3*d/4) (2*d))
      (slice X f g a (a+d)) (cut f g a) := by
  have hw := test hX hf hg ht
  have hu := mul_le_mul_of_nonneg_right hp h.pos.le
  have hv := h.frame hf hg ho (fun x hx => (ht x hx).trans (by linarith only [hu]))
  have hc := (isCut hf.measurable hg.measurable a).measurable
  refine localize hs he (window_window hX) (window_box ..) hw.window hw.window hc hc
    (h.cover hf) (Subset.refl _) ?_ (fun _ _ _ => Iff.rfl)
  intro z hz
  obtain ⟨h₁,h₂⟩ := hw.thin z hz
  have hd := h.pos
  refine ⟨by linarith only [h₁,hd],?_⟩
  have hh := hv.height z.re (h₁.trans (by linarith only [hd]))
  exact (abs_sub_le _ (face f g a z.re) _).trans_lt (by linarith only [h₂,hu,hh,hd])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end
