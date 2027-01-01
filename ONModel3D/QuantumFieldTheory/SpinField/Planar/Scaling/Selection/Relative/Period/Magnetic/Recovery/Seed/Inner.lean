module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe

/-! The sum on each open child is the derivative in precisely that slot. -/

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

open Local.Probe (vary vary_apply)

def variation (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (Z : Values n (J → Mass F u)) (A : Layout F u u k)
    (p : J → (Fin k → J) → ℝ) (X : Values n (J → Mass F u)) (c : J) :=
  ∑ w, p c w • ∑ j, vary η hA hu Z A w j X

omit [Nonempty J] in
theorem vary_harvest (j : Child m l) (w : Child m l → J) :
    vary η r.fit.one hu Z A w j (harvest K l v r U H u d) =
      ∑ i ∈ selected (pitch m d) (cube v), multiply n (A.product η r.fit.one hu)
        (Function.update (fun t => letter Z (w t)) j
          (rawAt K l d η r.fit.one r.upper U H i (w j) u)) := by
  let B (i : Site) : Values n (J → Mass F u) :=
    fun k c => rawAt K l d η r.fit.one r.upper U H i c u k
  have he : harvest K l v r U H u d = ∑ i ∈ selected (pitch m d) (cube v), B i := by
    funext k c
    simp only [harvest,B,Finset.sum_apply]
  rw [he,map_sum]
  exact sum_congr rfl fun i _ => vary_apply η r.fit.one hu Z A w j (B i)

include hp g₀ hr h hm hg hc hz in
theorem private_child (j : Child m l) (c : J) :
    (∑ i ∈ selected (pitch m d) (cube v),
      rawAt K l (d+1) η r.fit.one r.upper U H (shiftChild m l d j+i) c u) -
      ∑ w : Child m l → J, probability K c w •
        vary η r.fit.one hu Z A w j (harvest K l v r U H u d) ∈ kernel P := by
  simp only [vary_harvest,Finset.smul_sum]
  rw [sum_comm (s := univ) (t := selected (pitch m d) (cube v)),← sum_sub_distrib]
  refine (kernel P).sum_mem fun i hi => raw_parent (r := r) hp hr h H _ c _ fun w => ?_
  exact assigned_child (r := r) hp g₀ hr h hm hg hc hz hu
    ((mem_selected (S := cube v) Metric.isBounded_ball (pitch_pos m d)).mp hi) j w

include hp g₀ hr h hm hg hc hz in
theorem private_interior (c : J) :
    (∑ j : Child m l, ∑ i ∈ selected (pitch m d) (cube v),
      rawAt K l (d+1) η r.fit.one r.upper U H (shiftChild m l d j+i) c u) -
      variation η r.fit.one hu Z A (probability K) (harvest K l v r U H u d) c ∈ kernel P := by
  unfold variation
  simp only [Finset.smul_sum]
  rw [sum_comm (s := (univ : Finset (Child m l → J))),← sum_sub_distrib]
  exact (kernel P).sum_mem fun j _ => private_child hp g₀ hr h hm hg hc hz hu j c


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
