module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.GridShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Inner

/-! The fine marked graph satisfies the derivative recurrence with summable error in the exterior quotient. -/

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
    {B : Values n (J → Mass F u) →L[ℝ] Values n (J → Mass F u)}
    (hb : ∀ X c, letter (B X) c = variation η r.fit.one hu Z A (probability K) X c)

include hp g₀ hr h hg hc hz hg' hb in
theorem harvest_step (ha : Aperture F q v u s (width m) a) :
    harvest K l v r U H u (d+1) - B (harvest K l v r U H u d) -
      outsideCell U D H ha A hs (probability K) r p t (d+1) ∈ letterKernel P := by
  refine mem_letterKernel.mpr fun c => ?_
  change letter (harvest K l v r U H u (d+1)) c -
    letter (B (harvest K l v r U H u d)) c -
    letter (outsideCell U D H ha A hs (probability K) r p t (d+1)) c ∈ kernel P
  obtain ⟨A₀,h₀,_⟩ := h.active
  rw [hb,harvest_letter,child_sum hc h₀ hm.inner.le (hm.positive.trans hm.inner)
    hm.outer.le d,sub_right_comm,add_sub_assoc,add_sub_right_comm]
  exact (kernel P).add_mem
    (private_interior hp g₀ hr h hm hg hc hz hu c)
    (private_core (r := r) hp g₀ hr h hc hs hg' ha c)

include hp g₀ hr h hc hz hb in
theorem harvest_return (ha : Aperture F q v u s (width m) a) {V : Values n (Mass F q)}
    (he : Samples U D H r p t a (width m) P V)
    (ht : ∀ᶠ d in atTop, Prepared F q m p t a D d) :
    Small (letterKernel P) (fun d =>
      harvest K l v r U H u (d+1) - B (harvest K l v r U H u d) -
        ha.margin.forcing η r.fit.one r.upper V U A hs (probability K)) := by
  have ho := (he.outside ha A hs (probability K)).subsequence (f := Nat.succ) Nat.succ_injective
  refine ho.eventual ?_
  filter_upwards [ht,(tendsto_add_atTop_nat 1).eventually ht] with d hd hd'
  rw [sub_sub_sub_cancel_right]
  exact harvest_step (r := r) hp g₀ hr h hm hd hc hs hz hu hd' hb ha


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
