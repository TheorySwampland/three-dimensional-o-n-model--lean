module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose one constant clipping level and a positive tail rate for the entire admissible menu. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow

open Critical Reference MeasureTheory NonGaussian Filter Real
open Stress.Fixed Stress.Fixed.Construction
open WallGate.Door (predict)
open Mesh.Root.Block (width width_pos center)
open Survey (Index span thickness shell referenceMass surface)
open Contact (Parcel)
open Selection.Observation.Estimate
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg)
open Equator.Rigid (axialUnit)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m g j L k : ℕ} {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {w : List Signal.Mark} {α C M U D c : ℝ}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "Z₀" => M*(C*3)*(2*(C*Magnet.rangeFactor m g))

open Survey (panel)
open Meet.Mixing (mean)
variable {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ}

private theorem absorb {V U : ℝ} (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, (V*(U*exp (-c*j)))^2 ≤ exp (-c*j) := by
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).eventually_ge_atTop
    ((V*U)^2)] with j hj
  rw [← mul_assoc,mul_pow]
  refine (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans_eq ?_
  change exp (c*j) * _ = _
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

theorem window (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hm : 1 < width m) (hg : 8 ≤ g) (hf : Magnet.Correct ν ψ e ξ τ) :
    ∃ d ≥ 1, ∃ B ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L), d ≤ L → Chain.Admissible ν ψ e ξ τ P →
      ∀ {w : List Signal.Mark}, Parcel m g 0 j K w → ∀ ζ : ℝ, 0 < ζ →
        let T := panel K (shell m g (thickness 4 j)) (fun i a => ζ * Tag.mark i a) w
        let q := mean ((reader P).draw ν) T.sites
        ∀ i ∈ T.legs,
          (∑ a ∈ T.atoms, q (T.joint a) * (if B < |T.score q a i| then 1 else 0)) ≤ exp (-c*j) := by
  obtain ⟨d,hd,U,_,c,hc',D,_,hmenu⟩ := Magnet.menu hν Current.bounded_twist hf hm hg 0 K
  obtain ⟨α,C,_,_,ha,_,_,_⟩ := hf
  obtain ⟨H,hH,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨M,hM,hcenter⟩ := Single.center_upper ha hH hp
  obtain ⟨V,_,hcost⟩ := Cube.cost hν Current.bounded_twist
  have hC := ha.constant_pos
  refine ⟨d,hd,M*(C*3)*(2*(C*Magnet.rangeFactor m g))+1,
    le_add_of_nonneg_left (by unfold Magnet.rangeFactor; positivity),c,hc',?_⟩
  filter_upwards [hmenu,absorb (V := V) (U := U) hc'] with j hj hs L P hl hP w hw ζ hζ
  intro T q i _
  exact (terminal hcost hc hP.2.1 (hj.2 P hl hP hw) hm hg hj.1 hw ha hcenter hM hζ i).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow
end
