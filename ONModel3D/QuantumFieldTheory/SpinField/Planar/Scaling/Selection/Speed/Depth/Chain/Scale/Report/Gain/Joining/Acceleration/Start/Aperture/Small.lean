module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Coordinates
import Mathlib.Tactic.Positivity

/-! A finite set of distinct exterior points admits a common period unit small enough for all the old balls and the complete exterior test. -/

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

open Critical (Spacing)
open Letter.Period.Magnetic.Short (locations)
open Stress.Geometry (radius_pos)
open scoped Topology
local notation "ρ" => QFTInfra.Foundation.radius
variable {Ω : Set (Point 2)} {O : Family}

def Remote (F : Frame κ) (Ω : Set (Point 2)) (w O : Family) : Prop :=
  Gap Ω O ∧ ∀ i j, F.protect * (w.2 i).last F.ratio.val <
    ρ ((w.2 i).center - (O.2 j).center)

def smallWord (O : Family) (t : Spacing) : Fin O.1 → Item :=
  fun i => .inl ((O.2 i).center,t,(O.2 i).pin.2.2)

theorem small_positions (O : Family) (t : Spacing) : SamePoints O.2 (smallWord O t) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def unitAt (F : Frame κ) (n : ℕ) : Spacing :=
  ⟨F.period⁻¹^n,pow_pos (inv_pos.mpr F.period_pos) _⟩

omit [Fintype κ] in
theorem unit_limit (F : Frame κ) : Tendsto (fun n => F.protect * (unitAt F n).val) atTop (𝓝 0) := by
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.period_pos).le
    (inv_lt_one_of_one_lt₀ F.period_gt)
  simpa only [unitAt,mul_zero] using hu.const_mul F.protect

omit [Fintype κ] in
theorem Remote.shrink (hr : Remote F Ω w O) (ho : Function.Injective (locations O)) :
    ∀ᶠ n in atTop, Exterior F Ω w ⟨O.1,smallWord O (unitAt F n)⟩ := by
  have ht := unit_limit F
  have ha (i j : Fin O.1) :
      ∀ᶠ n in atTop, i ≠ j → Apart F.protect F.ratio.val
        (smallWord O (unitAt F n) i) (smallWord O (unitAt F n) j) := by
    by_cases h : i = j
    · exact .of_forall fun _ hn => (hn h).elim
    have hp : 0 < ρ ((O.2 i).center-(O.2 j).center) :=
      radius_pos (sub_ne_zero.mpr fun he => h (ho he))
    exact (ht.add ht).eventually (gt_mem_nhds (show (0:ℝ)+0 < ρ ((O.2 i).center-(O.2 j).center) by rwa [zero_add])) |>.mono
      fun _ hn _ => hn
  have hb (i : Fin w.1) (j : Fin O.1) :
      ∀ᶠ n in atTop, Apart F.protect F.ratio.val (w.2 i) (smallWord O (unitAt F n) j) := by
    exact (ht.const_add (F.protect * (w.2 i).last F.ratio.val)).eventually
      (gt_mem_nhds (by rw [add_zero]; exact hr.2 i j))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ha i)),
    eventually_all.mpr (fun i => eventually_all.mpr (hb i))] with n h₁ h₂
  refine ⟨fun _ => rfl,⟨fun i j hij => Or.inl (h₁ i j hij),?_⟩,h₂,?_⟩
  · intro i
    apply Slot.tuned_of_power F (p := -(n:ℤ))
    change F.period⁻¹^n = _
    rw [zpow_neg,zpow_natCast,inv_pow]
  intro i
  have he (t : Item) : t.pin.1 = t.center := by cases t <;> rfl
  obtain ⟨ε,hε,h⟩ := hr.1 i
  rw [he] at h
  exact ⟨ε,hε,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
