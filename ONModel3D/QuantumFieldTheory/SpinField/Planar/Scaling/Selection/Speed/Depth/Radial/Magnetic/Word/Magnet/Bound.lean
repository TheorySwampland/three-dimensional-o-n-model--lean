module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment.Second

/-! A uniform bound on a wall square from first moments, with the requested normalization taken at the final radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

def Strong (k D : ℕ) (B : ℝ) :=
  ∀ {r N : ℕ}, D ≤ r → D*r ≤ N → ∀ {X : Observable} {K : ℝ}, 0 < K →
    Continuous X → DependsOn X (box r : Set Site) →
    (∀ σ, |X σ| ≤ K * ((N:ℝ)/r)^k) →
    (∀ s, r ≤ s → s ≤ N → prediction X s ≤ K * ((N:ℝ)/s)^k) →
    Good N (predict N X) (B*K)

theorem strong (hk : 1 ≤ k) (hk' : k < 3) :
    ∃ D ≥ 1, ∃ B > (0:ℝ), Strong k D B := by
  obtain ⟨r₀,D,hr₀,hD,B,hB,h⟩ := Thermal.Heated.Insertion.Moment.second
    (ρ := (k:ℝ)) (Nat.cast_pos.mpr hk) (by exact_mod_cast hk')
  refine ⟨max r₀ D,hr₀.trans_le (le_max_left ..),B,hB,?_⟩
  intro r N hr hN X K hK hc hs hb hp
  have hr' := (le_max_left _ _).trans hr
  have hN' := (Nat.mul_le_mul_right r (le_max_right _ _)).trans hN
  have hl : 0 < r := hr₀.trans_le hr'
  have hm : r ≤ N := (Nat.le_mul_of_pos_left _ hD).trans hN'
  have hn : 0 < N := hl.trans_le hm
  have hl' : 0 < (r:ℝ) := Nat.cast_pos.mpr hl
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨predict_continuous _ hc,predict_depends hn hc
    (hs.mono (Finset.coe_subset.mpr (Cut.box_subset hm))),?_⟩
  have he (s : ℕ) : K * ((N:ℝ)/r)^k * ((r:ℝ)/s)^(k:ℝ) = K * ((N:ℝ)/s)^k := by
    rw [Real.rpow_natCast,mul_assoc,← mul_pow,div_mul_div_cancel₀ hl'.ne']
  have hf := h betaChi ⟨Threshold.betaChi_pos,le_rfl⟩ r N hr' hN' X
    (K * ((N:ℝ)/r)^k) (by positivity) ⟨.of_continuous hc,hs⟩ hb fun s h₁ h₂ => by
      rw [he,← show prediction X s = Thermal.Detect.prediction betaChi X s from
        prediction_wall hc.measurable s]
      exact hp s h₁ h₂
  rw [he,div_self hn'.ne',one_pow,mul_one] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
