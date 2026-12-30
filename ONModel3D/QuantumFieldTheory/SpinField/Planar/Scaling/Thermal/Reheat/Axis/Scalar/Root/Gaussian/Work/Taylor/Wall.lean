module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Nested

/-! Transfer a thermal mirror estimate to the surrounding wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff

open Shell (mirror)
open Contact (ScalarTest)

variable {p : ℝ} {Z : Observable → Prop}

def Gain (p : ℝ) (Z : Observable → Prop) : Prop :=
  ∃ (R : ℕ) (θ C : ℝ), 0 < θ ∧ 0 < C ∧
    ∀ (b : Length.Band) (r s : ℕ) (X : Observable) (B : ℝ),
      1 ≤ r → R ≤ r → 2*r ≤ s → (s:ℝ) * Thermal.m b ≤ θ →
        Reading b r X B → Z X → Volume.prediction b X s ≤ C * ((r:ℝ)/s)^p * B

theorem Reading.nonneg {b : Length.Band} {r : ℕ} {X : Observable} {B : ℝ}
    (h : Reading b r X B) : 0 ≤ B :=
  lpNorm_nonneg.trans (h.moment _ (.inl rfl))

theorem gain_of_mirror {R : ℕ} {θ C : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hC : 0 < C)
    (h : ∀ (b : Length.Band) (r s : ℕ) (X : Observable) (B : ℝ),
      1 ≤ r → R ≤ r → r < s → (s:ℝ) * Thermal.m b ≤ θ →
        Reading b r X B → Z X → mirror (XY.freeState b) X s ≤ C * ((r:ℝ)/s)^p * B) :
    Gain p Z := by
  obtain ⟨R₀,θ₀,D,hθ₀,hD,hw⟩ := Mirror.wallTransfer p hp.le
  refine ⟨max R R₀,min θ θ₀,D * (1 + C),lt_min hθ hθ₀,by positivity,?_⟩
  intro b r s X B hr hR hs hm hx hz
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hB := hx.nonneg
  have hb : Volume.prediction b X r ≤ B :=
    (Volume.prediction_le_norm b hr (by decide : 1 ≤ 6) hx.scalar.continuous).trans
      (hx.moment _ (.inr ⟨box (4*r),Cut.box_subset (by omega),rfl⟩))
  have hm₀ := m_nonneg (Length.in_band b.property)
  have hpred := hw b r s X (C * (r:ℝ)^p * B) hr ((le_max_right ..).trans hR)
    hs (hm.trans (min_le_right ..)) hx.scalar.continuous hx.scalar.support (by positivity)
    (fun l hl hu => by
      have hmass := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hm₀).trans
        (hm.trans (min_le_left ..))
      have hg := h b r l X B hr ((le_max_left ..).trans hR) (by omega) hmass hx hz
      have hl₀ : 0 < (l:ℝ) := Nat.cast_pos.mpr (by omega)
      refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (l:ℝ)^p)).trans_eq ?_
      rw [Real.div_rpow hr₀.le hl₀.le]
      field_simp)
  rw [Real.div_rpow hr₀.le hs₀.le,← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hs₀ p),mul_comm _ ((s:ℝ)^p)]
  refine hpred.trans ?_
  calc
    _ ≤ D * ((r:ℝ)^p * B + C * (r:ℝ)^p * B) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor
end
