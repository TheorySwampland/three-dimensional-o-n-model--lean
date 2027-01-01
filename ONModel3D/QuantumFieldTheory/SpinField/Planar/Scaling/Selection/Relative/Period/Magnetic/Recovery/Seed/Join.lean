module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Socket

/-! The local derivative at an occupied site and its exterior strip sum give the exact finite mixed read. -/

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

include hp g₀ hr h hg hl hf hz ht in
theorem combine_digits :
    Local.insertion η r.fit.one hu hm.positive_outer Z w T L₀ y (harvest K l v r U H u d) +
      L₀ (Local.read (slab U D H r p t (hm.stripWindow hu hs w y)
        (fun j => letter U (labels w j)) (width m) d) T) =
      L₀ (digits K law H w y d) := by
  rw [letter_socket (r := r) hp g₀ hr h hm hg hu hz hl hf w y T ht L₀,
    strip_socket (r := r) hp g₀ hr h hm hg hu hs hl hf w y T ht L₀,digits,map_sum]
  exact (split_digits (hm.positive.trans hm.inner) (hm.outer.trans hu).le m d w.1 y
    (fun i => L₀ ((advanceLaw K)^[d] (insertAt law H i) w))).symm

variable {V : Values n (Mass F q)}
    (ha : Aperture F q v u s (width m) a)
    (hw : ∀ j c, Z j c = widen (ha.margin.inner.trans ha.margin.outer).le η (U j c))
    (he : ∀ᶠ d in atTop, Prepared F q m p t a D d)

include hp g₀ hr h hl hf hw ht he in
theorem combine_limit {c : ℝ} (hc : Tendsto (fun d => L₀ (digits K law H w y d)) atTop (𝓝 c))
    (hm : Tendsto (fun d => L₀ (Local.read (portion ha hu hs w y r U D H p t d) T)) atTop
      (𝓝 (ha.margin.gapRead hu hs η r.fit.one V U w T L₀ y))) :
    Tendsto (fun d =>
      Local.insertion η r.fit.one hu ha.margin.positive_outer Z w T L₀ y
        (harvest K l v r U H u d) + ha.margin.gapRead hu hs η r.fit.one V U w T L₀ y) atTop (𝓝 c) := by
  have ht₀ := (hc.sub hm).add_const (ha.margin.gapRead hu hs η r.fit.one V U w T L₀ y)
  rw [sub_add_cancel] at ht₀
  exact ht₀.congr' (he.mono fun d hd => by
    have hx := combine_digits (r := r) hp g₀ hr h ha.margin hd hu hs hw hl hf w y T ht L₀
    exact congrArg (· + _) (sub_eq_iff_eq_add.mpr hx.symm))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
