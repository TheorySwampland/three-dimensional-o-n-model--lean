module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Mass

/-! All terminal calibrations on the same physical input have a common allowance and a strictly positive decay rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

open Selection.Observation.Estimate
variable {α c κ B : ℝ} {d : ℕ}

open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.WallGate.Door (predict)
open Recovery.Letter
open NonGaussian

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ C u : ℝ} {a : Signal.Mark}
    {P : Sensor (A × Tag.Bits) 0 L}

open Chain.Scale.Report.Gain.Carrier (reader)
open Survey (referenceMass)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Channel (width m) (A × Tag.Bits)}

def Menu (hν : IsFreeBoundaryState betaChi ν) (Z : Channel (width m) (A × Tag.Bits))
    (P : Sensor (A × Tag.Bits) 0 L) (g j : ℕ) (w : List Signal.Mark) (B κ c : ℝ) :=
  ∀ (i : Index w) (q : Spacing), |q.val⁻¹ / width L - ((w.get i).2.1:ℝ)| ≤ 1 →
    Charged hν P m g j (w.get i) q B κ c
      (referenceMass (K := Z) (g := g) (H := thickness 4 j)
        Tag.mark w ((reader P).draw ν) i)

theorem menu (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hf : Correct ν ψ e ξ τ)
    (hb : 1 < width m) (hg : 8 ≤ g) (k : ℕ) (Z : Channel (width m) (A × Tag.Bits)) :
    ∃ d ≥ 1, ∃ B ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ κ ≥ (0:ℝ),
    ∀ᶠ j : ℕ in atTop, 4 ≤ thickness 4 j ∧
      ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L), d ≤ L → Chain.Admissible ν ψ e ξ τ P →
      ∀ {w : List Signal.Mark}, Parcel m g k j Z w → Menu hν Z P g j w B κ c := by
  obtain ⟨C,hC,hcost⟩ := Cube.cost hν ht
  obtain ⟨α,hα,B,hB,d,hd,htar⟩ := uniform hν ht hf
    (rangeFactor m g)
  obtain ⟨c,hc,κ,hκ,hr⟩ := rated (k := k) (K := Z) hb hg hα hB d
  refine ⟨d,hd,budget C B,hB.trans (budget_le hC hB),c,hc,κ,hκ,?_⟩
  have he := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hp := he.const_mul (loss C B)
  rw [mul_zero] at hp
  filter_upwards [hr,hp.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with j hj hs
  refine ⟨hj.1,?_⟩
  intro L P hl hp w hw i q hq
  have ha := hj.2 hw i L (hd.trans hl)
  have hv : 0 < (w.get i).2.1 :=
    (Nat.mul_pos (width_pos m) (Nat.mul_pos (by omega : 0 < g) (by omega : 0 < thickness 4 j))).trans_le
      (hw.gaps.2.2.2 i).1
  exact charge hcost hC hB htar hd hl hp ha hc hs hq (mass P Tag.mark w i hp.2.1 hv ν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
