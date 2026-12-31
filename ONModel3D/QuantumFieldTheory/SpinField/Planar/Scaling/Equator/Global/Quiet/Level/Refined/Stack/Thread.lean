module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Ladder

/-! The integrated bound combines the delay estimate with the cost of the two short buffers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
open MeasureTheory Filter
open Latitude (widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Pencil (base top fee clip)

variable {G : Ground H} {a b d r B : ℝ}
    {f e : ℝ → ℝ≥0∞} {P Q Z : ℝ → Set ℂ} {s : ℝ}

def take (M : Set ℂ → VonNeumannAlgebra H) (x : H) (P Q Z : Set ℂ) :=
  chargeAt x (M P) (M Q) (M Z)

local notation "N" => planeNet G.net

structure Thread (G : Ground H) (x : H) (a s d : ℝ) (P Q Z : ℝ → Set ℂ)
    (f e : ℝ → ℝ≥0∞) : Prop where
  layer : ∀ r ∈ Local s, Rung (planeNet G.net) a s (P r) (Q r) (Z r)
  next : ∀ r ∈ Local s, ∀ t ∈ Local s, r+d ≤ t →
    ceiling a s (P r) (Z r) ⊆ stock a s (P t)
  actual : ∀ r ∈ Local s, f r ≤ take (planeNet G.net) x (P r) (Q r) (Z r)
  error : ∀ r ∈ Local s, take (planeNet G.net) x (P r) (stock a s (P r)) (Z r) ≤ e r

theorem ladder (v : Vacuum x) (w : Seamless N) (ha : 0 < a)
    {n : ℕ} {θ C l : ℝ} (h : Pencil.Shape n C l a θ) (ht : θ ∈ Latitude.belt)
    (hf : ∀ s ∈ widths, ∃ P Q Z, Thread G x a s d P Q Z f e) :
    Ladder G x a d (fun r => f r - e r) := by
  intro s hs
  obtain ⟨hb,hc,hm,hw,he,hh⟩ := canonical h ha ht hs v w
  obtain ⟨P,Q,Z,k⟩ := hf s hs
  let L r := N (floor a s (P r))
  let R r := N (ceiling a s (P r) (Z r))
  refine ⟨_,_,_,L,R,hw,he,hh.le,⟨fun r _ => w.planar.isotone (base_floor a s (P r)),
    fun r _ => w.planar.isotone subset_union_left,
    fun r hr => w.planar.isotone (k.layer r hr).ceiling,
    fun r hr t ht hlt => w.planar.isotone
      (subset_inter (k.next r hr t ht hlt) (k.layer r hr).ceiling)⟩,?_⟩
  intro r hr
  have hc' := k.layer r hr
  have hg := (hc'.panel hb hc).cost v w ((Cell.rim_union w hc'.rim hm).union hm)
  rw [tsub_le_iff_right,add_comm]
  exact (k.actual r hr).trans (hg.trans (add_le_add (k.error r hr) le_rfl))

theorem Bound.add {B' : ℝ} (h : Bound B f) (k : Bound B' e) :
    Bound (B+B') (fun r => f r + e r) := by
  obtain ⟨p,hp,h₁,h₂⟩ := h
  obtain ⟨q,hq,h₃,h₄⟩ := k
  refine ⟨fun r => p r + q r,hp.add hq,?_,?_⟩
  · rw [integral_add hp hq]
    exact add_le_add h₁ h₃
  filter_upwards [h₂,h₄] with r hi hj
  refine ⟨add_nonneg hi.1 hj.1,?_⟩
  rw [ENNReal.ofReal_add hi.1 hj.1]
  exact add_le_add hi.2 hj.2

theorem Bound.le {B' : ℝ} (h : Bound B f) (hb : B ≤ B')
    (he : ∀ r ∈ widths, e r ≤ f r) : Bound B' e := by
  obtain ⟨p,hp,h₁,h₂⟩ := h
  refine ⟨p,hp,h₁.trans hb,?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo),
    h₂] with r hr hm
  exact ⟨hm.1,(he r hr).trans hm.2⟩

theorem thread (v : Vacuum x) (w : Seamless N) (ha : 0 < a)
    {n : ℕ} {θ C l : ℝ} (h : Pencil.Shape n C l a θ) (ht : θ ∈ Latitude.belt)
    (hf : ∀ s ∈ widths, ∃ P Q Z, Thread G x a s d P Q Z f e)
    (hp : Pencil.Priced G x a B) (hd : 0 ≤ d) (hb : 0 < B) (he : Bound b e) :
    Bound (8000000*d*B+b) f := by
  have hh := ((ladder v w ha h ht hf).bound v hp hd hb).add he
  exact hh.le le_rfl fun _ _ => tsub_le_iff_right.mp le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
