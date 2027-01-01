module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Absent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Reuse

/-! Select a multiplier on each countable code. Prefer the exterior of the whole diagram whenever it is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}

local notation "budget" => K^endpoints s * expense κ L^marks s
local notation "limitCost" => D^endpoints s * q^marks s

theorem fibers (hν : IsFreeBoundaryState betaChi ν) (e : OrthonormalBasis κ ℝ (low Q Δ d))
    (F : ∀ j, κ → Test j) (G : ℕ → κ → Outer) (R : Spacing) (T A : ℝ) (B : ℕ)
    (O : Set (Point 2)) (hK : 1 ≤ K) (c : Code s) :
    ∃ Z : Observable, IsBoundedObservable Z ∧ (∀ σ, |Z σ| ≤ budget) ∧
      ∀ {x : Data s} (h : Fits R T A B x), Series hν e F G h K L D q →
        code R T B x = c →
        (∫ σ, Z σ ∂ν.toMeasure) = Tree.value hν e F G h ∧
        (∀ v : LocalBall T O, |∫ σ, Z σ * v.val σ ∂ν.toMeasure| ≤ limitCost) ∧
        ∀ (g : Place R A B x none O) (v : LocalBall T O),
          (∫ σ, Z σ * v.val σ ∂ν.toMeasure) = opened hν e F G h g v := by
  let P := fun x : Data s => ∃ h : Fits R T A B x, Series hν e F G h K L D q ∧ code R T B x = c
  by_cases ht : ∃ x, P x ∧ Place R A B x none O
  · obtain ⟨x,⟨h,hs,hc⟩,g⟩ := ht
    obtain ⟨Z,hZ,hb,he,hh,ho⟩ := hs.dual hK g
    refine ⟨Z,hZ,hb,fun h' _ hc' =>
      ⟨he.trans (same_value hν e F G h h' (hc.trans hc'.symm)),hh,fun g' v => ?_⟩⟩
    exact (ho v).trans (reuse hν e F G h h' g g' (hc.trans hc'.symm) v)
  have ht' : (∃ x, P x) → ∃ (x : Data s), P x ∧
      ∃ Z : Observable, IsBoundedObservable Z ∧ (∀ σ, |Z σ| ≤ budget) ∧
        (∫ σ, Z σ ∂ν.toMeasure) = Tree.read hν e F G R T A B x ∧
        ∀ v : LocalBall T O, |∫ σ, Z σ * v.val σ ∂ν.toMeasure| ≤ limitCost := by
    intro hp
    by_cases ha : ∃ x, P x ∧ ∃ i, Place R A B x i O
    · obtain ⟨x,hx,i,g⟩ := ha
      obtain ⟨h,hs,hc⟩ := hx
      obtain ⟨Z,hZ,hb,he,hh,_⟩ := hs.dual hK g
      exact ⟨x,⟨h,hs,hc⟩,Z,hZ,hb,he.trans (read_eq hν e F G h).symm,hh⟩
    obtain ⟨x,hx⟩ := hp
    obtain ⟨h,hs,hc⟩ := hx
    refine ⟨x,⟨h,hs,hc⟩,?_⟩
    rw [read_eq hν e F G h]
    exact hs.absent hK O
  by_cases hp : ∃ x, P x
  · obtain ⟨x,⟨h,_,hc⟩,Z,hZ,hb,he,hh⟩ := ht' hp
    rw [read_eq hν e F G h] at he
    refine ⟨Z,hZ,hb,fun {y} h' hs hc' =>
      ⟨he.trans (same_value hν e F G h h' (hc.trans hc'.symm)),hh,fun g _ => ?_⟩⟩
    exact (ht ⟨y,⟨h',hs,hc'⟩,g⟩).elim
  have hb := mul_nonneg (pow_nonneg (zero_le_one.trans hK) (endpoints s))
    (pow_nonneg (zero_le_one.trans (expense_ge κ L)) (marks s))
  exact ⟨fun _ => 0,⟨measurable_const,0,fun _ => abs_zero.le⟩,fun _ => abs_zero.le.trans hb,
    fun {x} h hs hc => (hp ⟨x,h,hs,hc⟩).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
