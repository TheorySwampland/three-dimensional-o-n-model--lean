module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density.Detection
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth

/-! At a temperature regular for all uniform windows, an individual
neutral cosine is invisible to every fixed power of a magnetic test
in probe units. This contradicts detection at any growing sequence of
dyadic records. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density

open QuantumFieldTheory.SpinField Planar Planar.Scaling Thermal
open Critical Filter MeasureTheory PhaseDiagram Synchronous
open NonGaussian (betaChi)
open Bond (State Observable)
open Bond.Single.Barrier.Compact.Variable (Active)
open Bond.Single.History.Moment (DX)
open StatisticalMechanics
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {j r : ℕ → ℕ} {p : Ultrafilter ℕ} {q : XY.Charge Site}
    {ρ K M b : ℝ} {g : SpinTest 2}

private theorem center_pair (ν : State) (X Y : Observable) :
    (∫ σ, Line.center ν X σ * Y σ ∂ν.toMeasure) =
      ProbabilityTheory.covariance Y X ν.toMeasure := by
  change E ν (Line.center ν X * Y) = _
  rw [← cov_eq_covariance,cov,mul_comm Y X,mul_comm (E ν Y)]
  change _ = cov ν X Y
  rw [Line.cov_inner]
  exact (Line.inner_read ν (Line.center ν X) Y).symm

theorem invisible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hq : ∀ z : Circle, q (fun _ => z) = 1) (hρ : ρ < 3)
    (hg : HasCompactSupport ⇑g) (m : ℕ) :
    Tendsto (fun n : ℕ => ((2:ℝ)^n)^ρ *
      (∫ σ, Line.center ν (cosine q) σ *
        samplePower ν hS f g m (reciprocal (2^n) (by positivity)) σ ∂ν.toMeasure))
          atTop (𝓝 0) := by
  have hfree := free_unique hν NonGaussian.Threshold.free_at_chi
  subst ν
  let ν := XY.freeState betaChi
  let z := fun n : ℕ => (probeUnit ν S f (reciprocal (2^n) (by positivity))).val
  obtain ⟨_,C,_,_,hh⟩ := Equator.Rigid.calibration hν hS hf
  have hz : ∀ᶠ n : ℕ in atTop, z n ^ 2 * (boxSum ν (2^n) / ((2:ℝ)^n)^3) ≤ C := by
    filter_upwards [hh (fun n => 2^n) (fun n => by positivity)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))] with n hn
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
    exact hn.2
  refine (Response.Field.decay hreg hb hq hS hg hz m hρ).congr fun n => ?_
  rw [center_pair]
  rfl

private theorem divide_bound {a : ℝ} {X : Observable} {s n : ℕ}
    (ha : Active ν ρ K M s n X) (hρ : 0 < ρ) (hK : 0 < K) (hM : 0 < M)
    (hs : 0 < s) : K * |a / DX ν X (Bond.width 1 n)| ≤ M * |(n:ℝ)^ρ * a| := by
  have hd := ha.pos hK hM hs
  have hh : K ≤ M*(n:ℝ)^ρ*DX ν X (Bond.width 1 n) := by
    refine (le_mul_of_one_le_right hK.le
      (Real.one_le_rpow (show (1:ℝ) ≤ s by exact_mod_cast hs) hρ.le)).trans (ha.base.trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ?_ ?_ hρ.le) hM.le) hd.le
    · rw [Bond.width]; positivity
    · rw [Bond.width,one_mul]
      exact div_le_self (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq ?_
  rw [abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    mul_assoc,mul_div_cancel₀ _ hd.ne',mul_assoc]

theorem no_record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hq : ∀ z : Circle, q (fun _ => z) = 1)
    (h : Uniqueness.Realizes ν S f (fun i => 2^(j i)) Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hj : Tendsto j atTop atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ 2^(j i))
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (2^(j i)) (Line.center ν (cosine q))) : False := by
  obtain ⟨g,m,c,hg,hc,hd⟩ :=
    detect_record (X := fun _ => Line.center ν (cosine q)) hν hS hf h hk hρ hr hK hM ht hm ha
  have hu := (invisible hν hS hf hreg hb hq hr hg.1 m).comp (hj.mono_left hk)
  have hle : K * |c| ≤ M * |(0:ℝ)| := by
    refine le_of_tendsto_of_tendsto (hd.abs.const_mul K) (hu.abs.const_mul M) ?_
    filter_upwards [ha,ht.eventually (eventually_gt_atTop 0)] with i hi hi'
    simpa only [Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat] using
      (divide_bound (a := ∫ σ, Line.center ν (cosine q) σ *
        samplePower ν hS f g m (reciprocal (2^(j i)) (h.pos i)) σ ∂ν.toMeasure)
          hi hρ hK hM hi')
  rw [abs_zero,mul_zero] at hle
  exact (mul_pos hK (abs_pos.mpr hc)).not_ge hle

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density
