module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Assembly

/-! A separated coarse entry expands over the exact vacancy assignments and genuine fine words in its own component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)
open Roster (Words pull)
open Parent (Central)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter (Word)
open Turn
open Draw (Marked output Choice)
open Regroup (options mem_options discarded)
open Raise (child_free child_cover)

variable {J : Finset (Grid m)} {M : Finset Site} (η : Wide)
    (pad : A) (P L : Site → Word A m → Law A)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
    (a : Words A U) {p : Marked}
    (hc : Draw.Cluster m H p.2) (he : output m p.2 = Y)
    (hY : Y ⊆ U \ M) (hP : ∀ y ∈ U, Central J (P y)) (hL : ∀ y ∈ U, Central J (L y))

local notation "K" => Roster.pay pad P a
local notation "K'" => Roster.pay pad L a

set_option maxHeartbeats 1400000

def area (J : Finset (Grid m)) (Y : Finset Site) (V : Finset (Finset Site)) :=
  Register.support V ∪ Raise.children J Y V

def body (J : Finset (Grid m)) (hc : Draw.Cluster m H p.2) (he : output m p.2 = Y)
    (V : ↥(options m (U \ M) p)) (x : Words A (area J Y V.val)) :=
  let hv := (mem_options.mp V.property).1
  let hD := hc.1.mono hv
  let hf : Fits m u r δ Y V.val := he ▸ places g hc.1 hv p.2
  raw g η hD l.edge (child_free J _ _) l.small l.lattice hf (child_cover J _ _) d W
    (Roster.record hD x)

def shade (J : Finset (Grid m)) (hc : Draw.Cluster m H p.2) (he : output m p.2 = Y)
    (V : ↥(options m (U \ M) p)) (x : Words A (area J Y V.val)) :=
  Regroup.active (K x) (K' x) Y (discarded m p V.val) • body g l η d W J hc he V x

include hP hL in
theorem shade_row (hR : output m p.2 ⊆ U \ M) (V : ↥(options m (U \ M) p)) :
    (∑ x, shade g l η pad P L d W a J hc rfl V x) =
      pieces g η J pad P L l.edge l.small l.lattice d W hc (U \ M) V.val
        (Roster.pull (hR.trans sdiff_subset) a) := by
  have hv := mem_options.mp V.property
  have hD := hc.1.mono hv.1
  rw [pieces,dite_eq_left hv,row,Raise.applyRows]
  refine Fintype.sum_equiv (Roster.recordEquiv hD pad
    (child_free J (output m p.2) V.val)) _ _ fun x => ?_
  exact congrArg (· • body g l η d W J hc rfl V x)
    (Roster.kernel_row pad P L a x hD (Subset.refl _) (discarded m p V.val)
      (hR.trans sdiff_subset) hP hL)

include hc he hY hP hL in
theorem scattered_eq :
    scattered g η J pad P L l.edge l.small l.lattice d W U Y p
        (Roster.pull (hY.trans sdiff_subset) a) =
      ∑ V : ↥(options m (U \ M) p), ∑ x, shade g l η pad P L d W a J hc he V x := by
  subst Y
  rw [scattered_at g η J pad P L l.edge l.small l.lattice d W U hc,
    scatter_local g η J pad P L l.edge l.small l.lattice d W U hc
      (hY.trans sdiff_subset) hY,scatter,Finset.sum_apply]
  let f (V : Finset (Finset Site)) := pieces g η J pad P L l.edge l.small l.lattice d W hc
    (U \ M) V (Roster.pull (hY.trans sdiff_subset) a)
  have hh : ∑ V ∈ options m (U \ M) p, f V = ∑ V ∈ p.1.powerset, f V := by
    refine sum_subset (filter_subset _ _) ?_
    intro V hV hn
    have hv : ¬ Vacancy m (U \ M) p.2 V := fun h => hn (mem_options.mpr h)
    unfold f
    rw [pieces,dite_eq_right hv,Pi.zero_apply]
  refine hh.symm.trans ?_
  rw [← sum_attach]
  exact sum_congr rfl fun V _ =>
    (shade_row g l η pad P L d W a hc hP hL hY V).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
