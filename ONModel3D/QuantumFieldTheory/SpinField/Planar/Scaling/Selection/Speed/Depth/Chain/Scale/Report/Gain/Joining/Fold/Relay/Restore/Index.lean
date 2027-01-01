module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite set of template sites becomes distinguishable by the rounded label at every sufficiently large depth, uniformly over all insertion centers and scales. -/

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

variable [Fintype κ]

def positions (b : Book κ) : Finset (Point 2) :=
  (univ.biUnion (fun z : κ => univ.biUnion
    (fun w : (b.inner z).support => univ.image w.val.val.point))) ∪
  (univ.biUnion (fun z : κ => univ.biUnion
    (fun w : (b.outer z).support => univ.image w.val.val.outer)))

theorem front_mem (b : Book κ) (z : κ) (w : (b.inner z).support) (k : Fin w.val.val.length) :
    w.val.val.point k ∈ positions b :=
  mem_union_left _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_biUnion.mpr
    ⟨w,mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩⟩)

theorem rear_mem (b : Book κ) (z : κ) (w : (b.outer z).support) (k : Fin w.val.val.length) :
    w.val.val.outer k ∈ positions b :=
  mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_biUnion.mpr
    ⟨w,mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩⟩)

def Separate (b : Book κ) (j : ℕ) :=
  ∀ x ∈ positions b, ∀ y ∈ positions b, x ≠ y → 2 < (j:ℝ)*dist x y

theorem separate (b : Book κ) : ∀ᶠ j in atTop, Separate b j := by
  apply (eventually_all_finset _).mpr
  intro x _
  apply (eventually_all_finset _).mpr
  intro y _
  by_cases h : x = y
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have hf : Tendsto (fun j : ℕ => (j:ℝ)*dist x y) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (dist_pos.mpr h)
  exact (hf.eventually_gt_atTop 2).mono fun _ hh _ => hh

def location (b : Book κ) (p : Site) (r : Spacing) (y : Site) : Point 2 :=
  if h : ∃ x ∈ positions b, point p r x = y then h.choose else 0

theorem locate (h : Separate b j) (hz : Layout.Zone m N j p R ρ τ r)
    {x : Point 2} (hx : x ∈ positions b) :
    location b p r (point p r x) = x := by
  have hj : (j:ℝ) ≤ r.val := by
    have ht : (j:ℝ) ≤ (j:ℝ)^(4*N) :=
      le_self_pow₀ (Nat.one_le_cast.mpr hz.positive) (by have := hz.exponent; omega)
    have hw : (1:ℝ) ≤ 128 * width m :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (width_pos _))
    exact ((ht.trans (le_mul_of_one_le_left (by positivity) hw)).trans hz.lower).trans
      (hz.thin.trans (mul_le_of_le_one_left r.property.le hz.unit_le))
  have he : ∃ y ∈ positions b, point p r y = point p r x := ⟨x,hx,rfl⟩
  rw [location,dite_eq_left he]
  by_contra hn
  have hd := Layout.point_pair p r he.choose x
  rw [he.choose_spec.2,dist_self,zero_add] at hd
  exact (h _ he.choose_spec.1 x hx hn).not_ge
    ((mul_le_mul_of_nonneg_right hj dist_nonneg).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
