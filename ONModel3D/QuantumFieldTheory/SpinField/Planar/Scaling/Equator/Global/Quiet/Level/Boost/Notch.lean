module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite roofs that do not lose height when the horizontal
interval is long. Only their support and their upper height enter
the two advance bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open UniqueCFT.Entropy.Notch (opening)
open Corner.Thin (slit InBand)

variable {f g : Profile}

structure Cover (c a r h : ℝ) (f : Profile) : Prop where
  roof : Roof f
  height : ∀ x, f x ≤ h
  support : ∀ x, 0 < f x → |x-c| < a+r
  fills : ∀ x, |x-c| ≤ a → h/2 ≤ f x

theorem finite_hats (c a : ℝ) (hr : 0 < r) (hh : 0 < h)
    (F : Finset ↥(Icc (c-a) (c+a))) :
    ∃ f, Roof f ∧ (∀ x, f x ≤ h) ∧ (∀ x, 0 < f x → |x-c| < a+r) ∧
      ∀ y ∈ F, tent y.val h (h/r) ≤ f := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,.zero,fun _ => hh.le,fun _ h => (lt_irrefl _ h).elim,by simp⟩
  | @insert y F hy ih =>
    obtain ⟨f,hf,hb,hs,hg⟩ := ih
    refine ⟨_,hf.join (Roof.hat (z := y.val) hh.le (div_pos hh hr)),fun x => max_le (hb x)
      (max_le hh.le (sub_le_self _ (mul_nonneg (div_pos hh hr).le (abs_nonneg _)))),?_,?_⟩
    · intro x hx
      rcases lt_max_iff.mp hx with ho|ho
      · exact hs _ ho
      have hk : 0 < h-h/r*|x-y.val| := (lt_max_iff.mp ho).resolve_left (lt_irrefl _)
      have he : |x-y.val| < r := (mul_lt_mul_iff_right₀ (div_pos hh hr)).mp
        ((sub_pos.mp hk).trans_eq (div_mul_cancel₀ _ hr.ne').symm)
      obtain ⟨hl,hu⟩ := abs_lt.mp he
      exact abs_lt.mpr ⟨by linarith only [hl,y.property.1],by linarith only [hu,y.property.2]⟩
    intro x hx t
    rcases Finset.mem_insert.mp hx with rfl|h'
    · exact le_max_right _ _
    exact (hg x h' t).trans (le_max_left _ _)

theorem cover (c a : ℝ) (hr : 0 < r) (hh : 0 < h) : ∃ f, Cover c a r h f := by
  let L := Icc (c-a) (c+a)
  let U := fun y : L => {x | h/2 < tent y.val h (h/r) x}
  have ho (y : L) : IsOpen (U y) := isOpen_lt continuous_const (continuous_tent _ _ _)
  have hu : L ⊆ ⋃ y, U y := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change h/2 < tent x h (h/r) x
    simp [tent,max_eq_right hh.le,half_lt_self hh]
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U ho hu
  obtain ⟨f,hf,hb,hs,hg⟩ := finite_hats c a hr hh F
  refine ⟨f,hf,hb,hs,fun x hx => ?_⟩
  have hm : x ∈ L := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    exact ⟨by linarith only [hl],by linarith only [hr]⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hF hm)
  obtain ⟨hy,hi⟩ := mem_iUnion.mp hy
  exact (show h/2 < tent y.val h (h/r) x from hi).le.trans (hg y hy _)

theorem Cover.inside (q : Cover c a r h f) : opening f ⊆ box c (a+r) 0 h :=
  fun z hz => ⟨q.support _ ((show 0 < z.im from hz.1).trans hz.2),hz.1,
    (show z.im < f z.re from hz.2).trans_le (q.height _)⟩

theorem Cover.point (q : Cover c a r h f) (ha : 0 < a) (hh : 0 < h) :
    (opening f).Nonempty :=
  ⟨⟨c,h/4⟩,show (0:ℝ) < h/4 by positivity,
    show h/4 < f c from (by linarith only [hh] : h/4 < h/2).trans_le
      (q.fills _ (by simpa using ha.le))⟩

theorem Cover.layers (q : Cover c a r h f) (hr : 0 < r)
    (hz : z ∈ slit c a (h/2)) (hne : z.im ≠ 0) :
    z ∈ opening f ∪ box c (a+r) (-h) 0 := by
  rcases hne.lt_or_gt with hneg|hpos
  · exact .inr ⟨by linarith only [hz.1,hr],
      by linarith only [(abs_lt.mp hz.2).1,hneg],hneg⟩
  exact .inl ⟨hpos,(abs_lt.mp hz.2).2.trans_le (q.fills _ hz.1.le)⟩

theorem Cover.band (q : Cover c a r h f) (hh : 0 < h) :
    InBand c (a+r) h (opening f ∪ box c (a+r) (-h) 0) := by
  rintro z (hz|hz)
  · have ht := q.inside hz
    exact ⟨ht.1,by rw [abs_of_pos ht.2.1]; exact ht.2.2⟩
  exact ⟨hz.1,abs_lt.mpr ⟨hz.2.1,hz.2.2.trans hh⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
