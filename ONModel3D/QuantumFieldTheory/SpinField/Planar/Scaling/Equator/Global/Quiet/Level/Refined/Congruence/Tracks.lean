module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Transport
import Mathlib.Tactic.Linarith

/-! Parallel measurement of all sublevels inside the two windows.
The original mesh on one side contains the preimages of the levels
used on the rotated side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Refined.Cell (tile anchor anchor_mem envelope Resolves index algebra)
open Refined.Section (Axis)
open Refined.Valuation (Strips)
open Refined.Refinement (mem_live restrict)
open UniqueCFT.Geometry.Wedge (Motion)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {φ : ℂ → ℂ} {A E V B : Set ℂ} {U : Motion H}
    {a a' b u : ℝ} {c : ℂ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ} {h : Strips (Finset ι)} {h' : Strips (Finset ι')}

theorem ExactRow.below (m : ExactRow u b D φ c h) (hb : 0 < b)
    (d : Resolves (envelope u) D (disk (envelope u) φ b c k))
    (_f : Resolves (envelope u) D B) :
    h.below k (index (envelope u) D B) =
      index (envelope u) D (B ∩ disk (envelope u) φ b c k) := by
  rw [Cell.index_inter d]
  ext i
  rw [Strips.below,Finset.mem_filter,Finset.mem_inter]
  refine and_congr_right fun hi => ?_
  have hx := (m.mark hb d).actual i (Cap.alive hi)
  simpa only [Strips.below,Finset.mem_filter,Finset.mem_univ,true_and] using hx

theorem image_disk (hb : B ⊆ V) (hb' : φ '' B ⊆ V) (c : ℂ) (k : ℕ) (b : ℝ) :
    φ '' (B ∩ disk V φ b c k) = (φ '' B) ∩ disk V id b c k := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,_,hh⟩,rfl⟩
    have he := mem_image_of_mem φ hx
    exact ⟨he,hb' he,hh⟩
  rintro ⟨⟨x,hx,rfl⟩,_,ht⟩
  exact ⟨x,⟨hx,hb hx,ht⟩,rfl⟩

theorem tracks (hb : 0 < b) (d : Rays (envelope u) D φ b) (d' : Rays (envelope u) D' id b)
    (hc : Axis c) (g : ExactRow u b D φ c h) (g' : ExactRow u b D' id c h')
    (hl : h.last = h'.last) : Tracks (Pairs (envelope u) D D' φ A) h h' := by
  refine ⟨hl,?_⟩
  rintro _ _ ⟨X,hx,f,f',rfl,rfl⟩ k
  have e := d c hc k
  have e' := d' c hc k
  rw [g.below hb e f,g'.below hb e' f']
  refine ⟨_,inter_subset_left.trans hx,f.inter e,?_,rfl,?_⟩
  · rw [image_disk f.inside f'.inside]; exact f'.inter e'
  rw [image_disk f.inside f'.inside]

theorem Transport.transfer (m : Transport M x Ω φ A U) (hu : u ∈ Ioo (1:ℝ) 2)
    (v : Setup M x Ω u a b φ A E) (w : Setup M x Ω u a' b id (φ '' A) (φ '' E))
    (g : Coordinate (envelope u) φ) (hb : 0 < b) (ha : a ≤ 2*b) (ha' : a' ≤ 2*b) (hi : E ⊆ A) :
    constant M x Ω A E + v.alternate =
      constant M x Ω (φ '' A) (φ '' E) + w.alternate := by
  have h := m.twins v.mesh.chart w.mesh.chart v.frame w.frame
  have hp := mapped g v.D hb
  have hq := mapped (native hu) w.D hb
  rw [m.correction v.mesh.tested.unit v.mesh.tested.base.vacuum.unit
    v.frame.opened v.target.opened hi]
  unfold Setup.alternate
  rw [h.transfer m.state m.vacuum v.mesh.tested w.mesh.tested
    ⟨E,hi,v.target,w.target,rfl,rfl⟩ (hp.far v.mesh.small_tiles hb ha) (hq.far w.mesh.small_tiles hb ha')
    (tracks hb v.rays w.rays (.inl rfl) hp.x hq.x rfl)
    (tracks hb v.rays w.rays (.inr (.inl rfl)) hp.y hq.y rfl)
    (tracks hb v.rays w.rays (.inr (.inr rfl)) hp.z hq.z rfl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
