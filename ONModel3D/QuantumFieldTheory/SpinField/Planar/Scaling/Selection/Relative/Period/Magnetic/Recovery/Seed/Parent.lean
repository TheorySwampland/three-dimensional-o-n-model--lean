module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.ReplaceSlot

/-! Averaging the private child assignments gives exactly the parent observable for any location of the insertion. -/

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

def parentWord (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ)
    (H : (↥D → J) → Jet ℂ n) (i : Site) (w : Child m l → J) (z : Site → J) :=
  translated H i z * ∏ j, emission K n l d (w j) (fun y => z (shiftChild m l d j + y))

omit [Nonempty J] in
theorem parent_identity (H : (↥D → J) → Jet ℂ n) (i : Site) (j : J) (z : Site → J) :
    coupled K l (d+1) H i j z =
      ∑ w : Child m l → J, probability K j w • parentWord K l d H i w z := by
  rw [coupled,emission_step,mul_sum]
  exact sum_congr rfl fun w _ => mul_smul_comm _ _ _

include hp hr h in
theorem raw_parent (H : (↥D → J) → Jet ℂ n) (i : Site) (j : J)
    (W : (Child m l → J) → Values n (Mass F u))
    (hw : ∀ w, Displays η r.fit.one r.upper U P (pitch m (d+1)) (footprint m l (d+1) D i)
      (parentWord K l d H i w) (W w)) :
    rawAt K l (d+1) η r.fit.one r.upper U H i j u -
      ∑ w, probability K j w • W w ∈ kernel P := by
  have hy := Displays.average (probability K j) (parentWord K l d H i) W hw
    (parent_identity H i j)
  have hx := rawAt_display (η := η) (P := P) (U := U) (hA := r.fit.one)
    (hq := r.upper) (K := K) H i j hy.contained h.period
  exact hx.equal hp hr h.empty hy (Subset.refl _)

omit [Nonempty J] in
include hp g₀ hr h hg hm hz hc in
theorem assigned_child (hi : Local.Grid.point (pitch m d) i ∈ cube v)
    (j : Child m l) (w : Child m l → J) :
    Displays η r.fit.one r.upper U P (pitch m (d+1))
      (footprint m l (d+1) D (shiftChild m l d j + i))
      (parentWord K l d H (shiftChild m l d j + i) w)
      (multiply n (A.product η r.fit.one hu) (Function.update (fun t => letter Z (w t)) j
        (rawAt K l d η r.fit.one r.upper U H i (w j) u))) := by
  exact marked_slot (r := r) hp g₀ hr h hm hg hz hi hu (GridLaw.pitch_of h.period (d+1))
    (fun t => (hc.center t).trans (pitch_offset m d 1 (Full.position m l t)).symm)
    (fun t => by rw [hc.scale,pitch_add]) (parent_shift m l d) w j


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
