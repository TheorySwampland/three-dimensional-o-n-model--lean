module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Outer

/-! The contribution in the gap uses a separate aperture. Every active slot can be read at its original value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open Recovery.Local (cube core)
variable [Nonempty J] (hp : Full.Chart η P R) (g₀ : Full.Chart η Q R)
    (hr : Initial.Place.Invariant F R)
    (h : Stable η r.fit.one r.upper U Q K l)
    (hm : Margin F q v u s a)
    (hg : Prepared F q m p t a D d) {i : Site}

variable {A : Layout F u u (Report.zone m l).card}
    (hc : Cells m 1 (Full.position m l) A)
    (hs : ∀ j, s ≤ (A.scale j).val)
    {Z : Values n (J → Mass F u)}
    (hz : ∀ j c, Z j c = widen (hm.inner.trans hm.outer).le η (U j c))
    (hu : u < 1/2)

variable (hg' : Prepared F q m p t a D (d+1))

omit [Nonempty J] in
include hp g₀ hr h hc hg' in
theorem assigned_core (hi : Local.Grid.point (pitch m (d+1)) i ∈ core v A)
    (w : Child m l → J) :
    Displays η r.fit.one r.upper U P (pitch m (d+1)) (footprint m l (d+1) D i)
      (parentWord K l d H i w)
      (sampleAt U D H r p t (hm.window A hs).window (fun t => letter U (w t))
        (width m) (d+1) i) := by
  let W := (hm.window A hs).window
  have hz : W.zoom.val = 1 := rfl
  have hd : GridLaw F (W.zoom.val * pitch m (d+1)) := by
    rw [hz,one_mul]
    exact GridLaw.pitch_of h.period _
  have ht (j : Child m l) :
      W.center j = (W.zoom.val*pitch m (d+1)) • embed (shiftChild m l d j) := by
    rw [hz,one_mul]
    exact (hc.center j).trans (pitch_offset m d 1 (Full.position m l j)).symm
  have ht' (j : Child m l) : (W.scale j).val*pitch m d = W.zoom.val*pitch m (d+1) := by
    rw [hz,one_mul]
    exact (congrArg (· * pitch m d) (hc.scale j)).trans (pitch_add m d 1).symm
  have hy := hg'.sample (U := U) hp g₀ hr h.positive H r W hi hd ht
    (c₀ := fun _ => pitch m d) ht' (parent_shift m l d) (fun j => emission K n l d (w j))
    (fun t => letter U (w t)) (fun j => h.ordinary g₀ hr d (w j))
  rw [hz,one_mul] at hy
  exact hy

include hp g₀ hr h hc hg' in
theorem private_core (ha : Aperture F q v u s (width m) a) (c : J) :
    (∑ i ∈ selected (pitch m (d+1)) (core v A), rawAt K l (d+1) η r.fit.one r.upper U H i c u) -
      letter (outsideCell U D H ha A hs (probability K) r p t (d+1)) c ∈ kernel P := by
  have he : letter (outsideCell U D H ha A hs (probability K) r p t (d+1)) c =
      ∑ i ∈ selected (pitch m (d+1)) (core v A), ∑ w : Child m l → J, probability K c w •
        sampleAt U D H r p t (ha.margin.window A hs).window
          (fun j => letter U (w j)) (width m) (d+1) i := by
    funext j
    simp only [letter,outsideCell,slab,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
    exact sum_comm
  rw [he,← sum_sub_distrib]
  refine (kernel P).sum_mem fun i hi => raw_parent (r := r) hp hr h H i c _ fun w => ?_
  have he := Local.Grid.regular_core (h.positive.trans ha.margin.inner) A
  exact assigned_core (r := r) hp g₀ hr h ha.margin hc hs hg'
    ((mem_selected he.bounded (pitch_pos m (d+1))).mp hi) w


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
