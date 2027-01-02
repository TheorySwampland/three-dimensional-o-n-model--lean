module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Empty

/-! On an empty branch the padded row has absolute mass one. Only the genuine old and vacant supports pay for rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : Draw.empty.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) Draw.empty)) (hI : I ⊆ target m M Draw.empty)

local notation "R₀" => retained J Z Draw.empty v
local notation "M₀" => target m M Draw.empty
local notation "D₀" => discarded m Draw.empty v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I Draw.empty v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)
variable (η : Wide)
    (w : Finset Site → ℝ)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : ∑ a, W a = Report.vacuum F u η)

local notation "E₀" => Transmit.state s hp v g l prior d W η J
local notation "F₀" => state s hp v hI g l prior d W η J
local notation "Y₁" => Roster.rest (retained J Z Draw.empty v) (fun _ : Unit => place J Z I Draw.empty v)
local notation "Z₁" => Finset.image Action.Port.letter Y₁
variable (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)
local notation "R₁" => Transmit.resize s hp v g l prior d W pad P K η J
local notation "S₁" => resize s hp v hI g l prior d W pad P K η J
open Translation.Packet (empty_packet)
variable (Q₀ : Space F (r*(1/2+δ)) r (target m M Draw.empty) →L[ℝ] ℝ)
    {Q₁ : Space F (r*(1/2+δ)) r Z →L[ℝ] ℝ}
    (h₁ : Reading η o Placement.empty Q₁) (h₀ : Reading η o Placement.empty Q₀)
open Real (exp)
open Raise (shrinkCost)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
local notation "m₁" => shrinkCost F η (width m:ℝ)⁻¹
local notation "r₁" => shrinkCost F η r * Activity.size W

omit [Fintype C] in
theorem empty_site (J : Finset (Grid m)) (Z I : Finset Site) :
    place J Z I Draw.empty v = Z ∪ coreSites J I := by
  rw [place,Transmit.only]
  simp [Register.support]

include hI in
theorem empty_mass (x : Words C X₀) :
    ∑ a, |scalar v pad P K w J x a| = 1 := by
  have he : D₀ = ∅ := by simp [discarded,Register.output,Draw.empty]
  have h₁ : D₀ ⊆ I := he ▸ empty_subset _
  have h₂ : (∏ S ∈ Draw.empty.1, w S)⁻¹ = 1 := by simp [Draw.empty]
  simp only [scalar_reduced v hI,h₂,one_mul]
  rw [sum_reduced,ite_eq_left h₁,he]
  have hn (a : Words C I) : 0 ≤ row pad P K x ∅ a := by
    refine prod_nonneg fun y _ => ?_
    rw [ite_eq_right (notMem_empty _)]
    exact ((P y _).positive _).le
  simp only [abs_of_nonneg (hn _),row_sum,disjoint_empty_right,ite_true]

theorem empty_norm (J : Finset (Grid m)) :
    (∑ v : ↥(options m (A \ M) Draw.empty), ∑ x : Words C (place J Z I Draw.empty v),
      ∑ a, ‖resize s hp v hI g l prior d W pad P K η J x w a‖) ≤
      exp (3 * η.val) * m₁ ^ (Z ∪ coreSites J I).card *
        Activity.size prior * r₁ ^ ((Z ∪ coreSites J I) \ B).card := by
  let _ : Unique ↥(options m (A \ M) Draw.empty) := Transmit.unique _ _
  let v : ↥(options m (A \ M) Draw.empty) := default
  rw [Fintype.sum_unique]
  simp only [resize,norm_smul,Real.norm_eq_abs,← sum_mul]
  have hh := vacant_norm g l prior d W η (old s v J I) (packet hp v J I Z)
    (Transmit.only v) (fits s hp v hI g J)
  refine le_trans ?_ (hh.trans_eq ?_)
  · refine le_of_eq (sum_congr rfl fun x _ => ?_)
    exact (congrArg (· * ‖state s hp v hI g l prior d W η J x‖)
      (empty_mass v hI pad P K w x)).trans (one_mul _)
  rw [empty_site]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
