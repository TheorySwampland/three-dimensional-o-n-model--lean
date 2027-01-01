module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Joint

/-! The formal inserted column acts on every displacement by the derivative of the same coordinate series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ) (s j : ℕ)

    (u : List Signal.Mark)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem inserted_add (x y z : X) :
    inserted d R U mark s j u x (y+z) =
      inserted d R U mark s j u x y + inserted d R U mark s j u x z := by
  have he : charge d R s j x (y+z) = charge d R s j x y + charge d R s j x z :=
    funext fun _ => pull_add _ _ _ x y z
  exact (congrArg (signed mark U s j u x) he).trans (map_add _ _ _)

theorem inserted_smul (x y : X) (c : ℝ) :
    inserted d R U mark s j u x (c • y) = C c * inserted d R U mark s j u x y := by
  have he : charge d R s j x (c • y) = C c • charge d R s j x y :=
    funext fun _ => pull_smul _ _ _ x y c
  exact (congrArg (signed mark U s j u x) he).trans (map_smul _ _ _)

open Network

variable {α ι : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame α} {N : Flow.Tuning α} {r₀ : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B₀ : F.Solvable ι N r₀ o V) (i n : ℕ)

def measured (x : X) : X →ₗ[ℝ] (ι → ℝ) where
  toFun y a := coeff n (outer B₀ (inserted d R U mark) i j s x y a)
  map_add' y z := by
    funext a
    simp only [outer_coeff,inserted_add,map_add,mul_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c y := by
    funext a
    simp only [outer_coeff,inserted_smul,coeff_C_mul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_left_comm c]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm c]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ c _)

theorem measured_column (x y : X) (a : ι) :
    column B.toBasis B₀ (inserted d R U mark) i j s n (fun _ => x) y a =
      coeff n (outer B₀ (inserted d R U mark) i j s x y a) := by
  rw [column,sample_diagonal B.toBasis (fun v => outer_graded _ _ _ _ _ (B v)
    (fun k => inserted_grade d R U mark s j _ (B v))) n x
      (measured d R U mark s j B₀ i n x) (fun _ _ => rfl)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
