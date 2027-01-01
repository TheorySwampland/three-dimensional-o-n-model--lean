module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Basis

/-! The linearly extended columns remain homogeneous, centered and calibrated at the same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


open Critical
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Selection.Letter.Packet.Field (Model)
open Actual.Bridge (TracedAdmits TracedData level)

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m L : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {ν : ProbabilityMeasure Ω}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Layers A}
    {R S a : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Center (corrected)
variable {I : Type} [Fintype I] {p : Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}


namespace Directions

variable (a : Directions p B)

theorem grade [FiniteDimensional ℝ X] (s n i : ℕ) (ξ : X) :
    Actual.Jet.Graded n (fun x => a.field s x n i ξ) ∧
      Actual.Jet.Graded n (fun x => a.row s x n i ξ) := by
  constructor
  · simp_rw [field_apply]
    exact Actual.Jet.Graded.sum (S := univ)
      (f := fun j x => ⟪B j,ξ⟫ • corrected hκ p.lower p.F (a.V j) s x n i)
      (fun j _ => (Center.corrected_grade p.series (a.solved j) s n i).map
        (⟪B j,ξ⟫ • LinearMap.id))
  simp_rw [row_apply]
  exact Actual.Jet.Graded.sum (S := univ) (f := fun j x => ⟪B j,ξ⟫ • a.T j s x n i)
    (fun j _ => (((show Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous
      D p.W.sites p.geometry.floor (B j) p.Y p.F (a.V j) (a.T j) from a.solved j).graded
        s n i).2.map (⟪B j,ξ⟫ • LinearMap.id)))

theorem normalized (n : ℕ) :
    ∀ᶠ s in g, ∀ x, ∀ i ≤ 2*p.R s, ∀ ξ,
      Center.mean (positive (p.lower s i) hκ) (fun j => p.F s x j i)
        (fun j => a.field s x j i ξ) n = 0 := by
  filter_upwards [(eventually_all_finset (univ : Finset I)).mpr
    fun j _ => Center.centered p.series (a.V j) n] with s he x i hi ξ
  have hh (j : I) := he j (mem_univ _) x i hi
  simp only [Center.scalar,Center.mean] at hh
  simp only [Center.mean,field_apply,map_sum,map_smul]
  rw [sum_comm (s := range n),← sum_add_distrib]
  exact sum_eq_zero fun j _ => by
    rw [← smul_sum,← smul_add,hh,smul_zero]

theorem calibrated (n : ℕ) :
    ∀ᶠ s in g, ∀ x ξ, Reverse.center D p.W.sites (p.geometry.floor s) (a.row s x n (p.R s) ξ) =
      if n = 0 then ξ else 0 := by
  have h (j : I) : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous
      D p.W.sites p.geometry.floor (B j) p.Y p.F (a.V j) (a.T j) := a.solved j
  filter_upwards [(eventually_all_finset (univ : Finset I)).mpr
    fun j _ => (h j).equations n] with s he x
  have ha : (Reverse.center D p.W.sites (p.geometry.floor s)).comp (a.row s x n (p.R s)) =
      if n = 0 then LinearMap.id else 0 := by
    apply B.toBasis.ext
    intro j
    rw [LinearMap.comp_apply]
    change Reverse.center _ _ _ (a.row _ _ _ _ (B j)) = _
    rw [row_basis,(he j (mem_univ _) x).2.2]
    split <;> rfl
  intro ξ
  change ((Reverse.center _ _ _).comp (a.row _ _ _ _)) ξ = _
  rw [ha]
  split <;> rfl

end Directions

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
