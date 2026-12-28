module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rescale

/-! The normalized heated profile has two identical component
contributions. After dividing by two the coherent delayed measures
give exactly the magnetic axis spectrum used by the rigidity test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical NonGaussian Filter MeasureTheory Set
open Equator.Rigid (line laplace damping damping_injective damping_add damping_finite
  damping_ae laplace_damping axialSpectrum AxialMeasure)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open QFTInfra.Foundation (Config)
open FirstZero.Ball (RealWord)

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ}

theorem component (P : FieldLaw 2) (hr : 0 < r) : profile P r = 2 * line P r := by
  have hi : Function.Injective (![axisPoint r,0] : Config 2 2) := by
    intro i j hu
    fin_cases i <;> fin_cases j <;> simp [axis_ne hr,Ne.symm (axis_ne hr)] at hu ⊢
  rw [profile,kernel,line,Equator.Magnetic.kernel,ite_eq_left hi]
  congr 1
  apply congrArg (limUnder atTop)
  funext j
  simp only [RealWord,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Rotation.probes,axisPoint,mul_comm]
  rfl

theorem strict (h : Strict (profile P) η) : Strict (line P) η := by
  obtain ⟨d,D,hd,hD,hh⟩ := h.growth
  refine ⟨h.gap,fun t ht => ?_,d,D,hd,hD,fun x y hx hy => ?_⟩
  · have hp := h.positive t ht
    rw [component P ht] at hp
    exact pos_of_mul_pos_right hp zero_le_two
  obtain ⟨h₁,h₂⟩ := hh x y hx hy
  rw [component P hx,component P (hx.trans_le hy)] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem physical (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hP : P ∈ family S) : AxialMeasure (axialSpectrum P) P := by
  obtain ⟨τ,hτ⟩ := delayed hS hg hη hc hC hP one_pos
  let σ := damping τ (-1)
  have hh (r : ℝ) (hr : 0 < r) : Delay P r (damping σ r) := by
    obtain ⟨ρ,hρ⟩ := delayed hS hg hη hc hC hP hr
    have he : damping σ r = ρ := by
      apply damping_injective 1
      change damping (damping (damping τ (-1)) r) 1 = damping ρ 1
      rw [damping_add,damping_add,show -1 + (r+1) = r by ring]
      have hu := hτ.later hr.le
      rw [add_comm] at hu
      exact hu.unique (hρ.later one_pos.le)
    rwa [he]
  have hex : ∃ μ, AxialMeasure μ P := by
    refine ⟨ENNReal.ofReal (1/2) • σ, Measure.ae_smul_measure (damping_ae.mpr hτ.energy) _,
      fun r hr => (damping_finite.mp (hh r hr).finite).smul_measure ENNReal.ofReal_ne_top,?_⟩
    intro r hr
    have hv := (hh r hr).reads 0 le_rfl
    rw [laplace_damping,add_zero,component P hr] at hv
    rw [laplace,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
    change 1/2 * laplace σ r = _
    rw [hv]
    ring
  rw [axialSpectrum,dite_eq_left hex]
  exact hex.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
