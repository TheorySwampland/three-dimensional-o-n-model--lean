module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step

/-! At each nearby real reading, the same two probes normalize all
external tests. Only the two scalar and vector renewal equations and
their bounded remainders are needed at that reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic.Report (Step colors)
open Network.Flow.Joint.Change (exterior)
open scoped Ring Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (h : Gap σ Q Δ d)

local notation "E" => Mass X.F u
local notation "W" => Table.Map X.F.Tone

def rate (σ : ℝ) (v : W) := X.m.a*X.discount σ * (factor X.o η v)⁻¹

def display (v : W) (I : E) (O : E →L[ℝ] ℝ) :=
  ordinary (X.magnetic h.room) X.c X.m.a (table X.m.a X.o η v)
    (exterior X.F X.h X.o v) I O

structure Near (σ : ℝ) (v : W) : Prop where
  unit : IsUnit (denominator X.F (X.discount σ) (table X.m.a X.o η v))
  expands : 1 < X.rate σ v

include h in
theorem near (s : Spectrum Q Δ) : ∀ᶠ v in 𝓝 X.base, X.Near σ v := by
  have hu : IsUnit (denominator X.F (X.discount σ) (table X.m.a X.o η X.base)) := by
    rw [base,← X.ladder]
    exact X.magnetic_unit s h
  have ht := (denominator X.F (X.discount σ)).continuous.continuousAt.comp
    (table_analytic X.m.a X.o η).continuousAt
  have hr : ContinuousAt (X.rate σ) X.base :=
    continuousAt_const.mul (X.gauge.analytic.continuousAt.inv₀ X.gauge.positive.ne')
  have he : 1 < X.rate σ X.base := by
    rw [rate,X.restore,base,X.gauge.initial,← div_eq_mul_inv]
    exact (one_lt_div (Real.rpow_pos_of_pos X.F.ratio.property _)).mpr
      (Real.rpow_lt_rpow_of_exponent_lt X.large (by linarith only [h.positive]))
  exact ((ht.eventually (Units.isOpen.mem_nhds hu)).and
    (hr.eventually (lt_mem_nhds he))).mono fun _ H => ⟨H.1,H.2⟩

def Signal (v : W) (I : E) (O : E →L[ℝ] ℝ) (y : ℕ → ℝ) (q : ℝ) :=
  ∃ w b, (X.display h v I O).Ordinary (X.rate σ v) w b y q

theorem read (v : W) (hv : X.Near σ v) (I : E) (O : E →L[ℝ] ℝ)
    (y : ℕ → ℝ) (q : ℝ) (he : X.Signal h v I O y q) (n : ℕ) :
    y n = (X.rate σ v)^n * q +
      (X.m.a * X.discount σ)^n * O (X.remainder h n v I) := by
  obtain ⟨w,b,hw⟩ := he
  exact High.split (X.magnetic h.room) X.c X.m.a _ _ I O X.m.positive hv.unit
    hv.expands hw n

def Normalized (v : W) (k : ℕ) (I : Fin 2 → E) (a : ℝ) :=
  ∀ i, ∃ y q, X.Signal h v (I i) (X.h.probe X.o k i v) y q ∧
    factor X.o η v ^ (2*k) * q = a

theorem normalize (v : W) (hv : X.Near σ v) (k : ℕ) (I : Fin 2 → E) (a : ℝ)
    (he : X.Normalized h v k I a) : X.first h k v I = a := by
  have he' (i : Fin 2) : factor X.o η v ^ (2*k) *
      X.h.probe X.o k i v (I i - X.remainder h 0 v (I i)) = a := by
    obtain ⟨y,q,hy,ha⟩ := he i
    obtain ⟨w,b,hw⟩ := hy
    have hu := X.read h v hv _ _ y q ⟨w,b,hw⟩ 0
    have ht : y 0 = X.h.probe X.o k i v (I i) := by
      rw [hw.base]
      let H := X.magnetic h.room
      change Line.move 0 (X.h.probe X.o k i v) ((1 + X.m.a • H.positive) (Line.atom (I i))) 0 = _
      rw [Line.move_apply,sub_zero,_root_.add_apply]
      change X.h.probe X.o k i v (Line.atom (I i) 0 + (X.m.a • H.positive) (Line.atom (I i)) 0) = _
      rw [(positive_causal H X.m.a).before _ le_rfl,Line.atom_apply,ite_eq_left rfl,add_zero]
    rw [ht,pow_zero,one_mul,pow_zero,one_mul] at hu
    rw [map_sub,hu,add_sub_cancel_right,ha]
  rw [first,_root_.smul_apply,_root_.sum_apply,Fin.sum_univ_two]
  change _ / 2 * (X.h.probe X.o k 0 v (I 0 - X.remainder h 0 v (I 0)) +
    X.h.probe X.o k 1 v (I 1 - X.remainder h 0 v (I 1))) = _
  linarith only [he' 0,he' 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
