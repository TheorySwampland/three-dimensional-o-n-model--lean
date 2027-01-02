module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window.Translate

/-! Recover both sides as explicit linear probes of the same field, including the original spin scaling on each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window

open Finset MeasureTheory StatisticalMechanics Critical Reference
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (Index Decoder tests Outer install)
open Recovery.Smooth.Exterior.Ball (Compact values)
open Recovery.Letter (Word)
open Joining.Experiment.Reading (shrink)
open QFTInfra.Foundation (Point)
open Inversion (outside decode probe amount)
open scoped Classical

variable {v i : Site} {m n N R K : ℕ} {Δ : ℝ}

def test (d : Probe → SpinTest 2) (Δ : ℝ) (m R : ℕ) (v i : Site)
    (hk : 2 ≤ K) (g : Index) : SpinTest 2 :=
  if h : i-v ∉ box (Square.erase K R) then
    (Inversion.amount Δ m)⁻¹ • (Inversion.amount Δ (Square.size R) •
      ∑ j, d (Inversion.probe Δ m (translated h hk g) j))
  else 0

theorem test_read (d : Probe → SpinTest 2) (Δ : ℝ) (m R : ℕ) (v i : Site)
    (hk : 2 ≤ K) (ω : Field 2) :
    values (test d Δ m R v i hk) ω = coordinates Δ m R v i hk (Reflection.read d ω) := by
  funext g
  by_cases h : i-v ∉ box (Square.erase K R)
  · simp only [values,test,coordinates,dite_eq_left h,decode,Reflection.read,
      map_smul,map_sum,smul_eq_mul]
  simp only [values,test,coordinates,dite_eq_right h,map_zero]

theorem test_center (hk : 2 ≤ K) (hi : i-v ∉ box (Square.erase K R))
    (Δ : ℝ) (m : ℕ) (ω : Field 2) :
    values (test (reflectedAt Δ) Δ m R v i hk) (center Δ m (Square.size R) v ω) =
      values tests ((shrink Δ m ω).comp (Reference.translate i)) :=
  (test_read ..).trans (coordinates_center hk hi Δ m ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window
end
