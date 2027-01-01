module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Move

/-! Two coordinate systems can differ from the original chart. The matched cells use the same reading after the motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Refined.Cell (envelope)
open Refined.Section (Axis)
open Refined.Valuation (Strips)
open Refined.Congruence (Transport Rays Setup ExactRow Tracks Pairs disk Coordinate constant mapped)
open UniqueCFT.Geometry.Wedge (Motion)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {φ ψ : ℂ → ℂ}
    {A E V B : Set ℂ} {U : Motion H} {a a' b u : ℝ} {c : ℂ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ} {h : Strips (Finset ι)} {h' : Strips (Finset ι')}

theorem image (hb : B ⊆ V) (hb' : φ '' B ⊆ V) (c : ℂ) (k : ℕ) (b : ℝ) (ψ : ℂ → ℂ) :
    φ '' (B ∩ disk V (ψ ∘ φ) b c k) = (φ '' B) ∩ disk V ψ b c k := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,_,hh⟩,rfl⟩
    have he := mem_image_of_mem φ hx
    exact ⟨he,hb' he,hh⟩
  rintro ⟨⟨x,hx,rfl⟩,_,ht⟩
  exact ⟨x,⟨hx,hb hx,ht⟩,rfl⟩

theorem track (hb : 0 < b) (d : Rays (envelope u) D (ψ ∘ φ) b) (d' : Rays (envelope u) D' ψ b)
    (hc : Axis c) (g : ExactRow u b D (ψ ∘ φ) c h) (g' : ExactRow u b D' ψ c h')
    (hl : h.last = h'.last) : Tracks (Pairs (envelope u) D D' φ A) h h' := by
  refine ⟨hl,?_⟩
  rintro _ _ ⟨X,hx,f,f',rfl,rfl⟩ k
  have e := d c hc k
  have e' := d' c hc k
  rw [g.below hb e f,g'.below hb e' f']
  refine ⟨_,inter_subset_left.trans hx,f.inter e,?_,rfl,?_⟩
  · rw [image f.inside f'.inside]; exact f'.inter e'
  rw [image f.inside f'.inside]

theorem motion (m : Transport M Ω Ω φ A U)
    (v : Setup M x Ω u a b (ψ ∘ φ) A E)
    (w : Setup M (U x) Ω u a' b ψ (φ '' A) (φ '' E))
    (g : Coordinate (envelope u) (ψ ∘ φ)) (g' : Coordinate (envelope u) ψ)
    (hb : 0 < b) (ha : a ≤ 2*b) (ha' : a' ≤ 2*b) (hi : E ⊆ A) :
    constant M x Ω A E + v.alternate =
      constant M (U x) Ω (φ '' A) (φ '' E) + w.alternate := by
  have h := m.twins v.mesh.chart w.mesh.chart v.frame w.frame
  have hp := mapped g v.D hb
  have hq := mapped g' w.D hb
  rw [correction m v.mesh.tested.unit v.mesh.tested.base.vacuum.unit
    v.frame.opened v.target.opened hi]
  unfold Setup.alternate
  rw [transfer h m.vacuum v.mesh.tested w.mesh.tested
    ⟨E,hi,v.target,w.target,rfl,rfl⟩ (hp.far v.mesh.small_tiles hb ha) (hq.far w.mesh.small_tiles hb ha')
    (track hb v.rays w.rays (.inl rfl) hp.x hq.x rfl)
    (track hb v.rays w.rays (.inr (.inl rfl)) hp.y hq.y rfl)
    (track hb v.rays w.rays (.inr (.inr rfl)) hp.z hq.z rfl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
