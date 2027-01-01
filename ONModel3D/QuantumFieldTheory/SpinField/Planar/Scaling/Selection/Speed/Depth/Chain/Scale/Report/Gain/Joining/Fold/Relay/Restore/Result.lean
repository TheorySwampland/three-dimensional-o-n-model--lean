module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same scale-wise readout recovers every term of the two menus. The uniform cap is fixed before the support and the requested error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1700000

open Critical Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Recovery.Letter (Sensor)
open QFTInfra.Foundation (Point radius)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open TreeJet.Replace (Frame localize)
open Layout (Readout level wall array batch mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n i L : ℕ} {p : Site} {R ρ τ r s : Spacing} {ε D η : ℝ}
    {A κ : Type} [Fintype A] {K : Channel (width m) A}
    {P : Sensor A 0 L} {b : Book κ} {F : Flow.Frame κ}
    {g : Readout A ℝ m N j ρ}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "l" => Layout.diameter ρ (Flow.Mark.Book.unit b) v * width L

variable [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}

open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Recovery.Letter.Restart (Repeated)

variable (h hi) (hL : (B:ℝ)^n ≤ R.val*width L)

include hL in
theorem resolve (hr : Ready hν h.interior P N j ρ D η) (hs : Separate b j) :
    Resolved hν h hi P (assign hν K P N j ρ D b p v T) D η := by
  refine ⟨assign_cap hν K P N j ρ (zero_le_one.trans hr.large) b p v T,
    small h hi L,?_,inside h hi hL,outside h hi hL,?_,?_⟩
  · change ∀ z, ∀ u : (b.inner z).support, ∀ k, points T u.val.val.point k ∈ box M
    intro z u k
    have hu := inside h hi hL z u k
    refine Critical.Cut.box_subset (Nat.sub_le M 1) (hu ?_)
    rw [Block.mem_move_box,sub_self,norm_zero]
    positivity
  · intro z u
    refine frame h hi hL hr hs (h.front hi z u) (h.margin.inner z u) ?_ (front_mem b z u)
    intro k
    exact ((u.val.property k).2.le.trans h.small).trans
      (by linarith only [(h.plan.zone i hi).small])
  intro z u
  exact frame h hi hL hr hs (h.rear hi z u) (h.margin.outer z u)
    (fun k => (Flow.Pattern.inverted_high u.val k).2.le) (rear_mem b z u)

omit [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem precision {D η : ℝ} (_hD : 1 ≤ D) (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, D * Real.exp (-((j:ℝ)^2)) ≤ η := by
  have he : Tendsto (fun j : ℕ => Real.exp (-((j:ℝ)^2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop))
  have hd := he.const_mul D
  rw [mul_zero] at hd
  exact hd.eventually_le_const hη

theorem available (hν : IsFreeBoundaryState betaChi ν)
    (ha : ∃ α₀ C, Growth ν α₀ C) (ρ : Spacing) :
    ∃ D ≥ (1:ℝ), ∀ η > (0:ℝ), ∀ b : Book κ, ∀ n₀ : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ {m N B n i L k : ℕ} {p : Site} {R r : Spacing} {δ ε : ℝ}
      {F : Flow.Frame κ} {K : Channel (width m) A},
    ∀ h : Layout.Context K N j B n p R ρ F b ε r, ∀ hi : i ≤ n,
    (B:ℝ)^n ≤ R.val*width L → ∀ P : Sensor A 0 L, Repeated L P.read →
    TreeJet.Thick.Twin ν δ k n₀ j → k ≤ N → Passive h.interior P j δ →
    ∃ g : Readout A ℝ m N j ρ, Resolved hν h hi P g D η := by
  obtain ⟨D,hD,hu⟩ := TreeJet.Elevation.uniform hν ha ρ
  refine ⟨D,hD,?_⟩
  intro η hη b n₀
  filter_upwards [separate b,eventually_ge_atTop n₀,precision hD hη] with
    j hs hn he m N B n i L k p R r δ ε F K h hi hL P hr ht hk hw
  exact ⟨_,resolve h hi hL (hν := hν)
    ⟨hD,(h.plan.zone i hi).unit_le,hr,hu,δ,k,n₀,hw,ht,hk,hn,he⟩ hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
