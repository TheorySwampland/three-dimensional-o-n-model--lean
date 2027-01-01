module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Pieces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.StripSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Portion

/-! Pair the parent sum and the exterior strip with one test to recover the exact finite sum of balanced digits. -/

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

open Local.Probe (labels vary vary_apply)
open Recovery.Local (strip chamber)
variable (hu : u < 1/2) (hs : s ≤ 1)
    {Z : Values n (J → Mass F u)}
    (hz : ∀ j c, Z j c = widen (hm.inner.trans hm.outer).le η (U j c))
    {law : Letter.Pattern J → Jet ℂ n}
    (hl : GridReads η r.fit.one r.upper U P law)
    (hf : Flight K l H law) (w : Letter.Pattern J) (y : Site)

variable (T : Values n (Table.Map (Flow.Slot.Local F u)))
    (ht : ∀ x, pair (P Placement.empty) x = Local.read x T)
    (L₀ : Module.Dual ℝ (Jet ℂ n))

include hp g₀ hr h hg hl hf ht in
theorem strip_socket :
    L₀ (Local.read (slab U D H r p t (hm.stripWindow hu hs w y) (fun j => letter U (labels w j)) (width m) d) T) =
      ∑ z ∈ selected (pitch m d) (strip v w.1 y), L₀ ((advanceLaw K)^[d] (insertAt law H z) w) := by
  rw [← ht,← Recovery.probe_apply,slab,map_sum]
  refine sum_congr rfl fun z hz => ?_
  have hf₀ := (Local.Grid.regular_strip (h.positive.trans hm.inner) w.1 y).bounded
  rw [Recovery.probe_apply]
  exact congrArg L₀ (read_strip (r := r) hp g₀ hr h hm hg hu hs hl hf w y
    ((mem_selected hf₀ (pitch_pos m d)).mp hz))

include hp g₀ hr h hg hl hf hz ht in
theorem letter_socket :
    Local.insertion η r.fit.one hu hm.positive_outer Z w T L₀ y (harvest K l v r U H u d) =
      if y ∈ w.1 then ∑ i ∈ selected (pitch m d) (cube v),
        L₀ ((advanceLaw K)^[d] (insertAt law H (offset m d y + i)) w) else 0 := by
  by_cases hy : y ∈ w.1
  · let j := w.1.equivFin ⟨y,hy⟩
    have he : harvest K l v r U H u d =
        ∑ i ∈ selected (pitch m d) (cube v), rawLetters K l r U H u d i := by
      funext k c
      simp only [harvest,rawLetters,Finset.sum_apply]
    rw [Local.insertion_mem _ _ _ _ _ _ _ _ hy,ite_eq_left hy,he,map_sum]
    refine sum_congr rfl fun i hi => ?_
    have hm' := (mem_selected (S := cube v) Metric.isBounded_ball (pitch_pos m d)).mp hi
    have ha := read_occupied (r := r) hp g₀ hr h hm hg hu hz hl hf w hm' j
    have hj : placeSite m d w.1 j = offset m d y := by
      rw [placeSite,show j = w.1.equivFin ⟨y,hy⟩ from rfl,Equiv.symm_apply_apply]
    rw [hj,ht,vary_apply] at ha
    rw [Local.Probe.occupied_apply]
    exact congrArg L₀ ha
  rw [Local.insertion_out _ _ _ _ _ _ _ _ hy,ite_eq_right hy]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
