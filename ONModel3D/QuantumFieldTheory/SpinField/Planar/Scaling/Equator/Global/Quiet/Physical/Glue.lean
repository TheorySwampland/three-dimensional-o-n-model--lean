module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Frontier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Shape
public import UniqueCFT.Entropy.Pulse.NotchSeam
public import UniqueCFT.Entropy.Contact.Seam
import Mathlib.Tactic.Linarith

/-! Glue back the two circular seams and the two sides of the slit.
All three identifications act on the same planar net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
    {A B F G U : Set ℂ} {v : ℝ}

theorem Facing.glue (h : Facing F G) (hm : Monotone M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r) (hf : IsOpen F)
    (hb : Bornology.IsBounded F) (hg : IsOpen G)
    (hu : IsOpen U) (hi : F \ closure G ⊆ U) :
    M (F ∩ U) = join (M (F ∩ G ∩ U)) (M (F \ closure G)) := by
  obtain ⟨p,q,r,hr,h⟩ := h
  have ha := hf.inter hu
  have hw := hb.subset (inter_subset_left (t := U))
  have h₀ : M (F ∩ U) ≤ M ((F ∩ U) \ sphere p r) := by
    apply hc r hr _ ha hw p
    intro z hz
    obtain ⟨s,hs,he⟩ := Metric.isOpen_iff.mp (ha.sdiff isClosed_sphere) z hz
    exact ⟨s,hs,he.trans sdiff_subset,hm he⟩
  refine le_antisymm (h₀.trans ?_) (join_le.mpr
    ⟨hm (fun _ hz => ⟨hz.1.1,hz.2⟩),hm (subset_inter sdiff_subset hi)⟩)
  apply hc r hr _ (ha.sdiff isClosed_sphere) (hw.subset sdiff_subset) q
  intro z hz
  have hz' : z ∈ (F ∩ G ∩ U) ∪ (F \ closure G) := by
    by_cases hzG : z ∈ G
    · exact .inl ⟨⟨hz.1.1.1,hzG⟩,hz.1.1.2⟩
    exact .inr ⟨hz.1.1.1,fun hcl =>
      (h z hz.1.1.1 hcl hzG).elim hz.1.2 hz.2⟩
  rcases hz' with hz'|hz'
  · obtain ⟨s,hs,he⟩ := Metric.isOpen_iff.mp
      (((hf.inter hg).inter hu).inter (ha.sdiff isClosed_sphere)) z ⟨hz',hz.1⟩
    exact ⟨s,hs,he.trans inter_subset_right,(hm (he.trans inter_subset_left)).trans (le_join_left ..)⟩
  obtain ⟨s,hs,he⟩ := Metric.isOpen_iff.mp
    ((hf.sdiff isClosed_closure).inter (ha.sdiff isClosed_sphere)) z ⟨hz',hz.1⟩
  exact ⟨s,hs,he.trans inter_subset_right,(hm (he.trans inter_subset_left)).trans (le_join_right ..)⟩

def east (B : Set ℂ) (v : ℝ) := B ∩ {z | v < z.re}
def west (B : Set ℂ) (v : ℝ) := B ∩ {z | z.re < -v}
def retain (B : Set ℂ) (v : ℝ) := east B v ∪ west B v

theorem east_open (hb : IsOpen B) (v : ℝ) : IsOpen (east B v) :=
  hb.inter (isOpen_lt continuous_const Complex.continuous_re)

theorem west_open (hb : IsOpen B) (v : ℝ) : IsOpen (west B v) :=
  hb.inter (isOpen_lt Complex.continuous_re continuous_const)

theorem retain_open (hb : IsOpen B) (v : ℝ) : IsOpen (retain B v) :=
  (east_open hb v).union (west_open hb v)

theorem retain_sub (B : Set ℂ) (v : ℝ) : retain B v ⊆ B := union_subset
  inter_subset_left inter_subset_left

theorem slit_open (hb : IsOpen B) (v : ℝ) : IsOpen (Price.slit B v) :=
  hb.inter (isOpen_lt Complex.continuous_re.abs continuous_const)

theorem retain_eq (h : HorizontalRemoval N) (hm : Monotone (planeNet N)) (hb : IsOpen B) (v : ℝ) :
    planeNet N (retain B v) = join (planeNet N (east B v)) (planeNet N (west B v)) :=
  le_antisymm (h.join (t := 0) (retain_open hb v) (east_open hb v) (west_open hb v)
    fun _ h _ => h) (join_le.mpr ⟨hm subset_union_left,hm subset_union_right⟩)

theorem rejoin (h : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (hm : Monotone (planeNet N)) (hb : IsOpen B) (hw : Bornology.IsBounded B) (v : ℝ) :
    planeNet N B = join (planeNet N (retain B v)) (planeNet N (Price.slit B v)) := by
  have ho := hb.inter (isOpen_ne_fun Complex.continuous_re (continuous_const (y := v)))
  refine le_antisymm ((h.vertical hr hb hw v).trans
    ((h.vertical hr ho (hw.subset inter_subset_left) (-v)).trans ?_))
    (join_le.mpr ⟨hm (retain_sub ..),hm inter_subset_left⟩)
  apply h.join (t := 0) (ho.inter (isOpen_ne_fun Complex.continuous_re continuous_const))
    (retain_open hb v) (slit_open hb v)
  rintro z ⟨⟨hz,h₁⟩,h₂⟩ _
  change z.re ≠ v at h₁
  change z.re ≠ -v at h₂
  rcases h₁.lt_or_gt with h₁|h₁
  · rcases h₂.lt_or_gt with h₂|h₂
    · exact .inl (.inr ⟨hz,h₂⟩)
    exact .inr ⟨hz,abs_lt.mpr ⟨h₂,h₁⟩⟩
  exact .inl (.inl ⟨hz,h₁⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
