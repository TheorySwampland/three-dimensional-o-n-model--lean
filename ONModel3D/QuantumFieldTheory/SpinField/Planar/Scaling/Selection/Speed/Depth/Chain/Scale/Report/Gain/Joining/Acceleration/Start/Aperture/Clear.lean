module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Attached

/-! Choose a tuned representative with its entire contact holes outside the assigned region. The old holes and their ownership remain unchanged. -/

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
open Network.Flow.Room (socket)
open scoped Topology
variable {Ω : Set (Point 2)} {O : Family}

def Clear (F : Frame κ) (N : Tuning κ) (Ω : Set (Point 2)) (w O : Family) : Prop :=
  Exterior F Ω w O ∧ ∀ i, Disjoint Ω
    (Weak.region (O.2 i).center (F.pit N (socket (O.2 i))))

def fineSpace (J : Type) [CommRing J] (F : Frame κ) (N : Tuning κ)
    (Ω : Set (Point 2)) (w : Family) : Submodule J (Space J) :=
  Submodule.span J {x | ∃ O, Clear F N Ω w O ∧ x = word J O}

omit [Fintype κ] [Algebra ℝ J] in
theorem fine_le : fineSpace J F N Ω w ≤ exteriorSpace J F Ω w := by
  refine Submodule.span_mono ?_
  rintro _ ⟨O,h,rfl⟩
  exact ⟨O,h.1,rfl⟩

omit [Fintype κ] in
theorem Clear.whole (h : Clear F N Ω w O) (hw : WholePins F N Ω w) :
    WholePins F N Ω (Flow.join w O) := by
  intro i hi
  cases i using Fin.addCases with
  | left i =>
    simp only [Flow.join,Fin.append_left] at hi ⊢
    exact hw i hi
  | right i =>
    simp only [Flow.join,Fin.append_right]
    exact Or.inr (h.2 i)

omit [Fintype κ] in
theorem Remote.clear (h : Remote F Ω w O) (ho : Function.Injective (locations O)) :
    ∀ᶠ n in atTop, Clear F N Ω w ⟨O.1,smallWord O (unitAt F n)⟩ := by
  have hu : Tendsto (fun n => (unitAt F n).val) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.period_pos).le
      (inv_lt_one_of_one_lt₀ F.period_gt)
  have he (i : Fin O.1) : ∀ᶠ n in atTop, Disjoint Ω
      (Weak.region (O.2 i).center (F.pit N (socket (smallWord O (unitAt F n) i)))) := by
    obtain ⟨ε,hε,hg⟩ := h.1 i
    have hx : (O.2 i).pin.1 = (O.2 i).center := by cases O.2 i <;> rfl
    rw [hx] at hg
    filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
    have hp : F.pit N (socket (smallWord O (unitAt F n) i)) ≤ (unitAt F n).val :=
      mul_le_of_le_one_left (unitAt F n).property.le
        (inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le))
    exact Set.disjoint_left.mpr fun y hy hi =>
      (hp.trans ((show (unitAt F n).val < ε from hn).le.trans (hg y hy))).not_gt hi
  filter_upwards [h.shrink ho,eventually_all.mpr he] with n hn hh
  exact ⟨hn,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
