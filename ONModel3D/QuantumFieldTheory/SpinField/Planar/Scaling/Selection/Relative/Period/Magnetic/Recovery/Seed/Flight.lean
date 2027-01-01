module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Descend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe

/-! Read the fine lattice likelihood with one translated test by any displayed graph on that support. -/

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

def layer (m : ℕ) (l : ℝ) (d : ℕ) (w : Letter.Pattern J) (D : Finset Site) (i : Site) :=
  forest m l d w.1 ∪ StatisticalMechanics.move i D

def tagged (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ) (w : Letter.Pattern J)
    (H : (↥D → J) → Jet ℂ n) (i : Site) (z : Site → J) :=
  translated H i z * algebraMap ℝ (Jet ℂ n) (likelihood K l d z w)

def GridReads (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (J → Mass F q)) (P : Probes n F u) (law : Letter.Pattern J → Jet ℂ n) :=
  ∀ (X : Finset Site) (e : ℝ), 0 < e → ∀ C : Layout F q u X.card, OnGrid X C e →
    ∀ z : ↥X → J, pair (P Placement.empty)
      (multiply n (C.product η hA hq) (fun i => letter U (z (X.equivFin.symm i)))) =
        law ⟨X,z⟩

def Flight [Nonempty J] (K : Reference.Channel (width m) J) (l : ℝ)
    (H : (↥D → J) → Jet ℂ n) (law : Letter.Pattern J → Jet ℂ n) :=
  ∀ (d : ℕ) (w : Letter.Pattern J) (i : Site),
    (advanceLaw K)^[d] (insertAt law H i) w =
      ∑ z : ↥(layer m l d w D i) → J, tagged K l d w H i (extend z) * law ⟨_,z⟩

theorem landed [Nonempty J] {law : Letter.Pattern J → Jet ℂ n}
    (hg : GridReads η hA hq U P law) (hf : Flight K l H law)
    {w : Letter.Pattern J} {i : Site} (he : 0 < e)
    (hx : Displays η hA hq U P e (layer m l d w D i) (tagged K l d w H i) x) :
    pair (P Placement.empty) x = (advanceLaw K)^[d] (insertAt law H i) w := by
  obtain ⟨C,b,hc,hb,hx⟩ := hx
  rw [equal_tests hx (Full.exterior_empty _ _),panel,pair_vector,hf]
  refine sum_congr rfl fun z _ => ?_
  have ht := hb (extend z)
  rw [extend_restrict (Subset.refl _)] at ht
  exact congrArg₂ (· * ·) ht (hg _ _ he _ hc z)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
