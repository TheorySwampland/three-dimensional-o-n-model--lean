module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Power.Given

/-! The auxiliary height is independent of the retained band. Choose
the inner words before the scale and the outer words afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical NonGaussian Network Network.Flow Filter MeasureTheory
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Equator.Rigid (Measured normalizedKernel)
open ContinuousLinearMap (adjoint)
open Network.Flow.Coordinate (read synth dual)
open Spherical.Height (Lift template)

variable {Q : FieldLaw 2} {Δ a b A B P d : ℝ} {κ : Type} [Fintype κ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

structure Candidate (s : Spectrum Q Δ) [FiniteDimensional ℝ (low Q Δ P)]
    (e : OrthonormalBasis κ ℝ (low Q Δ P)) (c : κ → Label a b →₀ ℝ)
    (y : κ → Outside →₀ ℝ) (A B d : ℝ) : Prop where
  inner : Lift e s c 1
  outer : Lift e s y (min (1/8) (B^P)⁻¹)
  bijective : Function.Bijective ((low Q Δ P).orthogonalProjectionOnto.comp
    (synth e (realize e c Q Δ)))
  control : Flow.Control (radial (normalizedKernel Q) Δ B)
    (synth e (realize e c Q Δ)) (read e (adjoint (realize e y Q Δ)))
    (dual e (realize e c Q Δ) (adjoint (realize e y Q Δ))) (B^d)
  protect : 4096 ≤ A
  ratio : A^2 < B
  large : 1 < B
  budget : ∀ᶠ C : ℝ in atTop, 0 < C ∧ (Mobius.Table.Sound (normalizedKernel Q)
    Δ (kit e c y) A B → Paid (normalizedKernel Q) Δ (kit e c y) A B C (B^d / B^3))

theorem room (hd : d < P) : ∀ᶠ B : ℝ in atTop, 36*B^d ≤ B^P := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hd)).eventually_ge_atTop 36] with B hb he
  rw [Real.rpow_sub hb] at he
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hb _)).mp he

variable {m : ℕ}
local notation "height" => (((m+2)*2:ℕ):ℝ)

theorem choose (s : Spectrum Q Δ) [FiniteDimensional ℝ (low Q Δ height)]
    (e : OrthonormalBasis κ ℝ (low Q Δ height)) (hm : 20 ≤ m) (hd : d < (m:ℝ))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hA : 4096 ≤ A) (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2) :
    ∃ c : κ → Label a b →₀ ℝ, ∀ᶠ B : ℕ in atTop,
      ∃ y : κ → Outside →₀ ℝ, Candidate s e c y A B d := by
  have hp₀ : 0 ≤ height := by positivity
  have hh : d < height := hd.trans_le (by exact_mod_cast (show m ≤ (m+2)*2 by omega))
  obtain ⟨c,hc,ht⟩ := template e s hν hS hp hQ hp₀ ha hab
    (hb.trans_lt (by unfold Mobius.Table.unit; norm_num))
  have hwgt := Mobius.Table.Power.weights_annular e hm hν hS hp hw hQ s.system
    hb hc.project hc.near
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨c,?_⟩
  filter_upwards [hwgt,hn.eventually (surplus hd),hn.eventually (room hh),
    hn.eventually_gt_atTop 1,hn.eventually_gt_atTop (A^2)] with B hB hs hr hl hT
  obtain ⟨y,hy,hf,_,hcontrol⟩ := ht B hl (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hn' := hy.near.trans (min_le_right _ _)
  rw [Real.rpow_natCast] at hn'
  obtain ⟨C₀,hC₀,hmass⟩ := (hB y hn').2 A hA hT
  refine ⟨y,hc,hy,hf,hcontrol _ (Real.rpow_pos_of_pos (one_pos.trans hl) _).le hr,
    hA,hT,hl,?_⟩
  filter_upwards [eventually_ge_atTop C₀] with C hC
  have hpos := hC₀.trans_le hC
  have := one_pos.trans hl
  refine ⟨hpos,fun h => pay h hpos (by positivity) hs fun ω => (hmass ω).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀.le hC _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
