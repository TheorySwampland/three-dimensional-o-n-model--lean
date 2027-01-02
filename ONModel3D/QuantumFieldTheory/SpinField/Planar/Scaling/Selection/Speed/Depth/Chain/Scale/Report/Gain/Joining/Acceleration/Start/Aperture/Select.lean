module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Fee

/-! Index precisely the pin neighborhoods owned by a physical region. Inactive pins on its boundary contribute nothing once the cutoffs have shrunk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Weak (Approach)
open MeasureTheory
open Network.Flow.Room (socket)
open Network.Flow.Joint.Density.Annulus (Total)
variable {Ω : Set (Point 2)} (hΩ : MeasurableSet Ω) (hz : ‖z‖ = 1)

open Network.Flow.Joint.Density (pointSet tipAt)
open Weak (peel)
open QFTInfra.Foundation (radius)

def selected (F : Frame κ) (N : Tuning κ) (Ω : Set (Point 2)) (w : Family) :=
  univ.filter fun i : pointSet w => Clip.holes F N (Clip.original w).unit i ⊆ Ω

def pins (F : Frame κ) (N : Tuning κ) (Ω : Set (Point 2)) (w : Family) :
    Clip.Pins w (selected F N Ω w) where
  pos := ⟨fun i => (Clip.original w).pos i.val,
    fun _ _ h => Subtype.ext ((Clip.original w).pos.injective h)⟩
  plain i := (Clip.original w).plain i.val

local notation "S" => selected F N Ω w
local notation "e" => pins F N Ω w
local notation "U" => Clip.Pins.unit (Clip.original w)
local notation "V" => Clip.Pins.unit (e)

omit [Fintype κ] in
theorem selected_in (i : S) : Clip.holes F N (V) i ⊆ Ω :=
  (mem_filter.mp i.property).2

omit [Fintype κ] in
theorem selected_out (hw : WholePins F N Ω w) {i : pointSet w}
    (hi : i ∉ S) {y : Point 2} (hy : y ∈ Ω) :
    F.pit N (U i) ≤ QFTInfra.Foundation.radius (y-(U i).1) := by
  have he := hw ((Clip.original w).pos i) (Clip.pin_index i)
  rcases he with hx|hx
  · exact (hi (mem_filter.mpr ⟨mem_univ _,hx⟩)).elim
  exact le_of_not_gt fun h => Set.disjoint_left.mp hx hy h

omit [Fintype κ] in
theorem selected_smooth (hw : WholePins F N Ω w) :
    Clip.smooth F N (V) Ω = Ω ∩ Clip.smooth F N (U) Set.univ := by
  ext y
  constructor
  · rintro ⟨hy,hh⟩
    refine ⟨hy,Set.mem_univ _,fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact hh ⟨i,hi⟩
    exact selected_out N hw hi hy
  rintro ⟨hy,_,hh⟩
  exact ⟨hy,fun i => hh i.val⟩

omit [Fintype κ] in
theorem selected_charge (hw : WholePins F N Ω w) {j : ℕ} (hj : 0 < j)
    {y : Point 2} (hy : y ∈ Ω) :
    Clip.score (Clip.charge F N j y) w =
      ∑ i : S, Clip.charge F N j y (w.2 ((e).pos i)).pin := by
  rw [Clip.sum_real]
  let f := fun i : pointSet w => Clip.charge F N j y (w.2 (Clip.index w i)).pin
  have he : ∑ i ∈ S, f i = ∑ i, f i := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have hh := selected_out N hw hi hy
    have hp' := (Clip.small hj (U i)).trans_le hh
    have hu : U i = ((w.2 (Clip.index w i)).pin.1,(w.2 (Clip.index w i)).pin.2.1) := by
      change socket (w.2 (Clip.index w i)) = _
      cases w.2 (Clip.index w i) <;> rfl
    rw [hu] at hh hp'
    refine Prod.ext ((Clip.countAt_zero _ _ _ _ _).mpr hp') ?_
    change Clip.adjust F N y (w.2 (Clip.index w i)).pin = 0
    exact Classical.byContradiction fun hn => hh.not_gt (Clip.support hn)
  exact he.symm.trans (Finset.sum_attach (S) f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
