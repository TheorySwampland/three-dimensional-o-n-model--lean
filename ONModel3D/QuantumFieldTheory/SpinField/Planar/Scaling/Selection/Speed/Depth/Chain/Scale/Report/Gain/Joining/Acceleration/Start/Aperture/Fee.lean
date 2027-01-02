module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Restriction

/-! The normalized spherical cap and the local unit test have identical mass on any piece containing the complete pin neighborhood or missing it. -/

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

def Own (F : Network.Flow.Frame κ) (N : Tuning κ) (Ω : Set (Point 2)) (g : Sphere) : Prop :=
  Weak.region g.1 (F.pit N g) ⊆ Ω ∨ Disjoint Ω (Weak.region g.1 (F.pit N g))

def WholePins (F : Network.Flow.Frame κ) (N : Tuning κ) (Ω : Set (Point 2)) (w : Family) : Prop :=
  ∀ i, (w.2 i).marks = 0 → Own F N Ω (socket (w.2 i))

omit [Fintype κ] in
theorem cap_supported (l : Leg) :
    ∀ᶠ j in atTop, ∀ y, normalized z (cap z (t₀ j) l) y ≠ 0 →
      y ∈ Weak.region l.1 (F.pit N (l.1,l.2.1)) := by
  have hp' : 0 < F.pit N (l.1,l.2.1) := (resize (F.finer _) _).2.property
  filter_upwards [fee_zero F N z l hp'
    (Ω := (Weak.region l.1 (F.pit N (l.1,l.2.1)))ᶜ)
    (fun _ h => le_of_not_gt h)] with j hj y hy
  exact Classical.byContradiction fun h => hy (congrArg Prod.snd (hj y h))

omit [Fintype κ] in
include hΩ hz in
theorem pin_cancel (l : Leg) (h : Own F N Ω (l.1,l.2.1)) :
    Approach Ω (fun j y =>
      normalized z (cap z (t₀ j) l) y • c j - Clip.adjust F N y l • c j) 0 := by
  rcases h with h|h
  · intro μ
    simp only [map_sub,map_zero]
    have hs (j) := cap_total hz (Clip.width_pos F N j) l (c j) μ
    have hf (j) := Clip.unit_total F N (l.1,l.2.1) (c j) μ
    have hi (j) := (hs j).1.sub (hf j).1
    refine ⟨.of_forall fun j => (hi j).mono_set (Set.subset_univ _),?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [cap_supported N z (F := F) l] with j hj
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · unfold Clip.adjust
      rw [← setIntegral_univ]
      rw [integral_sub (hs j).1 (hf j).1,← (hs j).2,← (hf j).2,sub_self]
    intro y hy
    have hs' : normalized z (cap z (t₀ j) l) y = 0 :=
      Classical.byContradiction fun hn => hy (h (hj y hn))
    have hf' : Clip.adjust F N y l = 0 :=
      Classical.byContradiction fun hn => hy (h (Clip.support hn))
    rw [hs',hf',zero_smul,sub_self]
  refine Approach.zero.congr ?_
  filter_upwards [cap_supported N z (F := F) l] with j hj
  filter_upwards [ae_restrict_mem hΩ] with y hy
  have hs' : normalized z (cap z (t₀ j) l) y = 0 :=
    Classical.byContradiction fun hn => Set.disjoint_left.mp h hy (hj y hn)
  have hf' : Clip.adjust F N y l = 0 :=
    Classical.byContradiction fun hn => Set.disjoint_left.mp h hy (Clip.support hn)
  rw [hs',hf',zero_smul,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
