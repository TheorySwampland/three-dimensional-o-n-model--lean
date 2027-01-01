module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.MixedPair

/-! The normalized two-color mixed pair is calibrated by the actual spin pair at the finer mesh. Both errors are measured on their own walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit axialUnit_exact)
open Magnetic.Word.Cube (Good)
open TreeJet.Replace (relocate)
open Survey (axis)
open Real
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical.Interaction
open scoped Classical Topology

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν} {C B η : ℝ}
    {x y : Site} {r n : ℕ} {F G X Y : Observable} {q : Spacing}

open Recovery.Letter
open Recovery.Layer.Band.Tree (combine width_combine)
open Mesh.Root.Block (width width_pos)
open Survey (span thickness)
variable {A : Type} [Fintype A] {m L D E g j : ℕ} {d : Site}
    {a a' : Signal.Mark} {P : Sensor (A × Tag.Bits) 0 L}
    {Q : Sensor (A × Tag.Bits) 0 (combine m L)} {u v κ κ' c : ℝ}
local notation "W" => width (combine m L)
local notation "S" => width L • d
local notation "R" => span m g (thickness 4 j) a (combine m L)
local notation "R'" => span m g (thickness 4 (j+1)) a' L

theorem scaled_support {l r : ℕ} (h : DependsOn F (box l : Set Site))
    (hl : 10*width l ≤ r) (z : ℝ) : DependsOn (z • F) (box r : Set Site) :=
  fun _ _ hv => congrArg (z * ·)
    ((h.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by unfold width at hl; omega : l ≤ r)))) hv)

set_option maxHeartbeats 1200000 in
theorem mixed (hc : Cube.Cost ν C) (hC : 1 ≤ C) (hB : 1 ≤ B) (hc₀ : 0 < c)
    (hs : 3*(C*B)^2*exp (-c*j) ≤ 1/16)
    (hd : ‖d‖ ≤ 2*(width m:ℝ))
    (hl : width m*a.2.1 ≤ a'.2.1) (hu : a'.2.1 < width m*(a.2.1+1))
    (hq : meshRadius q = a'.2.1*width L)
    (hn : 10*W ≤ R) (hr : 10*width L ≤ R')
    (h₁ : 16*R ≤ a.2.1*W) (h₂ : 16*R' ≤ a'.2.1*width L)
    (hQ : Magnet.Charged hν Q m g j a q B κ c u)
    (hP : Magnet.Charged hν P m g (j+1) a' q B κ' c v)
    (i : Fin 2) (ff : Continuous (Tag.average P i))
    (fp : DependsOn (Tag.average P i) (box L : Set Site))
    (fg : Continuous (Tag.average Q i))
    (fq : DependsOn (Tag.average Q i) (box (combine m L) : Set Site)) :
    |(∫ σ, ((√v)⁻¹ • Tag.average P i) (StatisticalMechanics.shift S σ) *
        ((√u)⁻¹ • Tag.average Q i) (StatisticalMechanics.shift (axis (a.2.1 * W)) σ) ∂ν.toMeasure) - 1| ≤ 1/16 := by
  obtain ⟨hp,hd'⟩ := location hd hl hu hq hn h₁ h₂
  obtain ⟨hp₁,hp₂⟩ := hP.2.2 0 (WallGate.origin_mem _) i
  obtain ⟨hq₁,hq₂⟩ := hQ.2.2 _ hp i
  have hr' : 1 ≤ R' := by have := width_pos L; omega
  have hn' : 1 ≤ R := by have := width_pos (combine m L); omega
  have hη : exp (-c*((j+1:ℕ):ℝ)) ≤ exp (-c*j) := by
    rw [exp_le_exp,Nat.cast_succ]
    linarith only [hc₀]
  have ht := hp₂.enlarge (by positivity) (mul_le_mul_of_nonneg_left hη (zero_le_one.trans hB))
  have hx := point (axialUnit hν q).val i (WallGate.origin_mem R')
  have hy := point (axialUnit hν q).val i (Critical.Cut.box_subset hn hp)
  refine le_trans ?_ hs
  refine mixed_bound hν hc (zero_le_one.trans hC) (zero_le_one.trans hB) (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
      (Nat.cast_nonneg _))) hr' hn' hd'
    (continuous_const.smul ff) (scaled_support fp hr (√v)⁻¹)
    (continuous_const.smul fg) (scaled_support fq hn (√u)⁻¹)
    hx.1 hx.2 hy.1 hy.2 hp₁ hq₁ ?_ ?_ (normalized hν S (axis (a.2.1 * W)) q i)
  · rw [Magnet.scaled]
    exact ht
  rw [Magnet.scaled]
  exact hq₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
