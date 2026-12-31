module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Paint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single switch of interval changes neither neighboring buffer, which can therefore be charged at its own baseline. -/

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

variable {u l b : ℝ} {f g : ℝ → ℝ} {z : ℂ}

def Switch (l b : ℝ) (f g : ℝ → ℝ) : Prop :=
  (∀ x ∉ Icc l (2*l), f x = g x) ∧
    (∀ x ∈ buffer l, x ∉ Icc l (2*l) → f x = b)

theorem Switch.symm (d : Switch l b f g) : Switch l b g f :=
  ⟨fun x hx => (d.1 x hx).symm,fun x hx hh => (d.1 x hh).symm.trans (d.2 x hx hh)⟩

theorem Switch.front_eq (d : Switch l b f g) (hz : z.re ∉ Icc l (2*l)) :
    z ∈ front P f ↔ z ∈ front P g :=
  Edge.front_eq (by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx using d.1 x hx)

theorem Switch.on_buffer (d : Switch l b f g) (hl : 0 < l) (hy : z.re ∈ buffer l)
    (hz : z.re ∉ Icc l (2*l)) :
    z ∈ front P f ↔ z ∈ above b := by
  refine front_const (by linarith only [hl,hy.1]) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy,isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx hx'
  exact d.2 x hx hx'

theorem Exterior.within (d : Exterior P Z u) (hf : Priced u f) (hl : 0 < l) (hb : |b| ≤ 8*u*l)
    (hz : ¬(z ∈ front P f ↔ z ∈ above b)) : |z.im-b| ≤ 8*u*(l+|z.re|) := by
  have hp := mul_nonneg (by have := d.pos; positivity : 0 ≤ 8*u) (abs_nonneg z.re)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hu := d.pos
  have hw : 0 ≤ 8*u*l := by positivity
  change ¬(z ∈ front P f ↔ b < z.im) at hz
  by_contra! he
  rcases lt_abs.mp he with h|h
  · exact hz (iff_of_true (d.high hf (by linarith only [h,hb₁])) (by linarith only [h,hp,hw]))
  · exact hz (iff_of_false (d.low hf (by linarith only [h,hb₂])) (by linarith only [h,hp,hw]))

theorem Exterior.step (d : Exterior P Z u) (hf : Priced u f) (hg : Priced u g)
    (hl : 0 < l) (hb : |b| ≤ 8*u*l) (hs : Switch l b f g) (hfg : g ≤ f) :
    Changes (above b) (pocket l b (8*u)) (outside l b (8*u)) (front P f) (front P g) Z := by
  have he {F G : ℝ → ℝ} (hF : Priced u F) (h : Switch l b F G) (w : ℂ)
      (hw : ¬(w ∈ front P F ↔ w ∈ above b)) :
      w ∈ pocket l b (8*u) ∪ outside l b (8*u) := by
    have hd := d.within hF hl hb hw
    by_cases hi : w.re ∈ Icc l (2*l)
    · exact Or.inl ⟨hi.1,hi.2,hd⟩
    have hn : w.re ∉ buffer l := fun ht => hw (h.on_buffer hl ht hi)
    exact Or.inr ⟨not_and_or.mp hn |>.imp le_of_not_gt le_of_not_gt,hd⟩
  refine ⟨isOpen_interior,isOpen_interior,d.test,front_anti hfg,d.separate _,?_,?_,?_,?_⟩
  · exact fun z hz => he hf hs z fun h => hz.2 (h.mpr hz.1)
  · exact fun z hz => he hg hs.symm z fun h => hz.2 (h.mp hz.1)
  · intro z hz
    have hi : z.re ∈ Icc l (2*l) := by
      by_contra hn
      exact hz.2 ((hs.front_eq hn).mpr hz.1)
    have hd : ¬(z ∈ front P f ↔ z ∈ above b) ∨ ¬(z ∈ front P g ↔ z ∈ above b) := by
      by_cases ht : z ∈ above b
      · exact Or.inl fun h => hz.2 (h.mpr ht)
      · exact Or.inr fun h => ht (h.mp hz.1)
    exact ⟨hi.1,hi.2,hd.elim (d.within hf hl hb) (d.within hg hl hb)⟩
  · intro z hz
    obtain ⟨hn,hh⟩ := d.probe hz
    have hu := d.pos
    exact ⟨Or.inl (by linarith only [hn,hl]),(abs_sub _ _).trans (by
      linarith only [hh,hb,mul_nonneg hu.le (abs_nonneg z.re)])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
