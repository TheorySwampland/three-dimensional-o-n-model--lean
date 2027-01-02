module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Flatten

/-! Read one full private channel on the refined cells while keeping the observation from the opposite hemisphere fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior

open Network Network.Flow Finset MeasureTheory Critical Reference
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Admissible Represents Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Letter.Period.Magnetic.Recovery
open Network.Flow.Slot (Mass Local)
open Precision.Visit (Same together displacement)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q B Δ : ℝ} {n k : ℕ}
    {D : Set (Point 2)} {L : Layout F u v n}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} {R : Mass F v →L[ℝ] ℝ}

open Letter.Period.Magnetic.Report (Step vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (step)
open Precision.Visit (Advances update_array read_children conditional read_integrable viewed
  read_equal flatten_word)

variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    (hμ : Stress.ConformalLaw μ Δ)
    (hR : Admits D B θ o hA hu R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)

local notation "J" => Full.Child m S.r
variable (P : (A → Mass F u) →L[ℝ] A → Mass F u)

include hR hμ hc hk in
theorem advance (ht : S.η = θ) (hy : Measures D B θ hA hu R Δ μ Y U Z)
    (hZ : Letter.Period.Magnetic.Initial.Moments μ Z) (ha : Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y) :
    Measures D B θ hA hu R Δ μ (S.action P S.op.base Y) (step Δ K U) Z := by
  intro n L hL w hw a
  refine Eq.trans (hR.product hL (fun i => ha Y hs hp (a i))) ?_
  rw [update_array L S θ hA hu R ht]
  have he (x : Fin n → J → A) :
      R (L.product θ hA hu (fun i => (Full.layout S).product θ hA hu (Y ∘ x i))) =
        ∫ ω, read_children S U w x ω * Z ω ∂μ.toMeasure := by
    rw [hR.array L (Full.layout S) hu Y x,Function.comp_def,
      hy _ _ (hL.refine _) _ (viewed L S hμ hw) (flatten_word x)]
    simp_rw [read_equal]
  let f := fun x : Fin n → J → A => ∏ i, Full.probability K (a i) (x i)
  simp_rw [he,← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ => (read_integrable L S hμ hw hZ U x).const_mul (f x))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [conditional S hc hk,sum_mul,mul_assoc,f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
