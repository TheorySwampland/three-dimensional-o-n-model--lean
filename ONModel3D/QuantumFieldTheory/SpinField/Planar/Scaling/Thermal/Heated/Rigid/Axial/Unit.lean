module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Conversion between the local level and the critical magnetic unit,
uniform in the choice of the limiting positive fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


open Length.Weak (level level_pos level_sq)
open Critical.Drop (axial)

theorem unit_pos (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ) (i : ℕ) :
    0 < m.unit r i := (Dose.Sphere.unit ..).property

theorem unit_axis (r : Bond.Radial Q Δ μ) (ht : 0 < t)
    (hw : Tendsto (fun n => (w n:ℝ)/m.u n) atTop (𝓝 t)) :
    Tendsto (fun n => m.unit r n ^ 2 * axial (m.law n) (w n)) atTop
      (𝓝 (2*t^(-2*Δ))) := by
  let q : Point 2 := Pi.single 0 t
  let y : Config 2 2 := ![0,q]
  let x (i : ℕ) : Fin 2 → Site := ![0,Pi.single 0 (w i : ℤ)]
  have hq : (0 : Point 2) ≠ q := fun he => ht.ne (by simpa [q] using congrFun he 0)
  have hy : Function.Injective y := Matrix.injective_pair_iff_ne.mpr hq
  have hx : Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · have he (i) : m.atSite i 0 = 0 := by ext; simp [Horizon.Scale.atSite,position]
      change Tendsto (fun i => m.atSite i 0) atTop (𝓝 (0 : Point 2))
      simp only [he]
      exact tendsto_const_nhds
    refine Reheat.position_axis (a := fun i => reciprocal (m.u i) (m.pos i))
      (y := w) (hw.congr fun i => ?_)
    rw [reciprocal,inv_mul_eq_div]
  have he : r.K 2 ![0,0] y = t^(-2*Δ) := by
    refine (((m.geometry r).pair 0 0 0 q hq).trans (ite_eq_left rfl)).trans ?_
    change Critical.Interaction.radius (0 - q) ^ (-2 * Δ) = _
    rw [zero_sub,interaction_radius,radius_neg,← interaction_radius]
    simp [q,Critical.Interaction.radius,Pi.single_apply,Real.sqrt_sq ht.le]
  have hl := Tangent.ambient_spin m.base m.mesh r m.heat m.small hy hx ![0,0]
  erw [he] at hl
  refine (hl.const_mul 2).congr' ?_
  filter_upwards [m.rows] with i hi
  have hf := free_regular (Length.in_band hi.band)
  change 2*(m.unit r i ^ 2 * spinMoment (m.law i) ![0,0] (x i)) = _
  rw [hi.state]
  simp only [spinMoment,Fin.prod_univ_two,x,Matrix.cons_val_zero,Matrix.cons_val_one,Critical.Drop.axial]
  erw [hf.symmetric.coordinate_pair hf.reflection.stationary 0 0 (Pi.single 0 (w i : ℤ))]
  norm_num only [sub_zero,show ((2 : ℕ+) : ℝ) = 2 by norm_num]
  ring

theorem level_lower (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ) :
    ∃ c > (0:ℝ), ∀ {t : ℝ}, 0 < t → ∀ {w : ℕ → ℕ},
      Tendsto (fun n => (w n:ℝ)/m.u n) atTop (𝓝 t) →
      ∀ᶠ n in atTop, c ≤ t^Δ * m.unit r n * level (m.β n) (w n) := by
  have hp := pointDecayConstant_pos
  refine ⟨Real.sqrt pointDecayConstant⁻¹,by positivity,fun {t} ht {w} hw => ?_⟩
  have hv := unit_axis r ht hw
  have hlim := hv.const_mul ((t^Δ)^2)
  have he : (t^Δ)^2 * (2*t^(-2*Δ)) = 2 := by
    rw [← Real.rpow_mul_natCast ht.le,show Δ * ((2:ℕ):ℝ) = 2*Δ by push_cast; ring,
      neg_mul,Real.rpow_neg ht.le]
    have hu : 0 < t^(2*Δ) := by positivity
    field_simp
  rw [he] at hlim
  filter_upwards [hlim.eventually_const_le one_lt_two,m.rows,
    hw.eventually_const_lt ht] with i hi hr hn
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (m.pos i)),zero_mul] at hn
  have hs : 1 ≤ w i := Nat.cast_pos.mp hn
  have hb := Length.in_band hr.band
  have ha : axial (m.law i) (w i) ≤ pointDecayConstant * level (m.β i) (w i)^2 := by
    rw [level_sq hb,hr.state]
    exact Record.Axis.regular_upper (free_regular hb) hs
  have hu := unit_pos m r i
  apply le_of_sq_le_sq _ (mul_pos (by positivity) (level_pos hb hs)).le
  rw [mul_pow,Real.sq_sqrt (by positivity),inv_le_iff_one_le_mul₀ hp,mul_pow]
  exact hi.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring))

theorem level_upper (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    (hm : Tendsto (fun n => (m.u n:ℝ) * Thermal.m (m.β n)) atTop (𝓝 0)) :
    ∃ C > (0:ℝ), ∀ {t : ℝ}, 0 < t → ∀ {w : ℕ → ℕ},
      Tendsto (fun n => (w n:ℝ)/m.u n) atTop (𝓝 t) →
      ∀ᶠ n in atTop, t^Δ * m.unit r n * level (m.β n) (w n) ≤ C := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨n,d,_,hd,hden⟩ := hg.density hη hc
  refine ⟨Real.sqrt (3/d),by positivity,fun {t} ht {w} hw => ?_⟩
  have hlim := (unit_axis r ht hw).const_mul ((t^Δ)^2)
  have he : (t^Δ)^2 * (2*t^(-2*Δ)) = 2 := by
    rw [← Real.rpow_mul_natCast ht.le,show Δ * ((2:ℕ):ℝ) = 2*Δ by push_cast; ring,
      neg_mul,Real.rpow_neg ht.le]
    have hu : 0 < t^(2*Δ) := by positivity
    field_simp
  rw [he] at hlim
  have hsw : Tendsto (fun i => (w i:ℝ)*Thermal.m (m.β i)) atTop (𝓝 0) := by
    have hh := hw.mul hm
    rw [mul_zero] at hh
    refine hh.congr fun i => ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr (m.pos _)).ne']
  have ht' : Tendsto w atTop atTop := by
    have hw' := hw.pos_mul_atTop ht (tendsto_natCast_atTop_atTop.comp m.late)
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp (hw'.congr fun i =>
      div_mul_cancel₀ _ (Nat.cast_pos.mpr (m.pos i)).ne')
  filter_upwards [hlim.eventually_le_const (by norm_num : (2:ℝ) < 3),m.rows,
    hsw.eventually_le_const zero_lt_one,ht'.eventually_ge_atTop n] with i hi hr hm' hn
  have ha : d * level (m.β i) (w i)^2 ≤ axial (m.law i) (w i) := by
    rw [level_sq (Length.in_band hr.band),hr.state]
    exact hden _ hr.band _ hn hm'
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),le_div_iff₀ hd,mul_pow]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (sq_nonneg _)).trans hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
