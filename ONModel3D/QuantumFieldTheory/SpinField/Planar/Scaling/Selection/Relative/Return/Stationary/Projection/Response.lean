module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation

/-! The derivative of the true posterior in a center coordinate
is the lattice sum of covariances against its actual tangent column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer (gradient shiftMap)
open Center Finset Module MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] {q : Letters A} {m : ℕ} {K : Channel (width m) A}
    {hk : K.push q = q} {e : Estimates hk}

def covarianceLinear (T : (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (f : regular hk) (d : ι →₀ ℕ) : Module.End ℝ (regular hk) :=
  (T d).comp (multiply f) -
    ∑ a ∈ antidiagonal d, (multiply (T a.1 f)).comp (T a.2)

omit [Fintype ι] in
theorem covarianceLinear_apply (T : (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (f g : regular hk) (d : ι →₀ ℕ) : covarianceLinear T f d g = covariance T f g d := by
  simp only [covarianceLinear,covariance,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,convolve]
  rfl

def covarianceSeries (T : (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (hh : Homogeneous q) (f : regular hk) (x : Site) :
    Series ι (regular hk) →ₗ[MvPowerSeries ι ℝ] Series ι (regular hk) :=
  lift fun d => (covarianceLinear T f d).comp (shiftMap hk hh x)

omit [Fintype ι] in
theorem covarianceSeries_term (T : (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (hh : Homogeneous q) (f : regular hk) (x : Site) (w : Series ι (regular hk)) (d : ι →₀ ℕ) :
    term d (covarianceSeries T hh f x w) =
      ∑ a ∈ antidiagonal d, covariance T f (shiftMap hk hh x (term a.1 w)) a.2 := by
  simp only [covarianceSeries,lift_term,LinearMap.comp_apply,covarianceLinear_apply]
  exact Finsupp.sum_antidiagonal_swap d (fun i j => covariance T f (shiftMap hk hh x (term j w)) i)

theorem posterior_euler_sum (he : Screen e) (hh : Homogeneous q)
    {S : ℕ → Finset Site} (hS : S = cubes.box ∨ ∃ i, S = puncture i)
    {h : Series ι (regular hk)} (h₀ : term 0 h = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)} (hT : Predicts (weight_box e h h₀) S T)
    (j : ι) (f : regular hk) (d : ι →₀ ℕ) :
    HasSum (fun x => (term d (covarianceSeries T hh f x (ofFn (rowEuler j (fun a => term a h))))).val)
      (rowEuler j (fun a => T a f) d).val := by
  let z (t : ℝ) := seriesDilation j t h
  let U (t : ℝ) (a : ι →₀ ℕ) := t^(a j) • T a
  have hz (t : ℝ) : term 0 (z t) = 0 := by simp [z,seriesDilation,h₀]
  have hU (t : ℝ) : Predicts (weight_box e (z t) (hz t)) S (U t) :=
    predicts_dilation j t h₀ hT
  have hrad := dilated_radial j h
  have hvel (n : ℕ) (a : ι →₀ ℕ) :
      velocity (fun t => (finiteWeights e (fun b => term b (z t)) (hz t) n).entry a) 1 =
        convolve (fun b => Meet.Restart.Layer.potential hk n (rowEuler j (fun c => term c h) b))
          (finiteWeights e (fun b => term b (z 1)) (hz 1) n).entry a := by
    have ht := weights_velocity e hz hrad 1 n a
    simpa only [z,seriesDilation,term_ofFn,dilation_velocity,rowEuler] using ht
  have hsum := velocity_of_entry (h := fun t b => term b (z t)) (T := U) he hh hS hz hrad
    (fun t => (hU t).approaches) f d 1 (rowEuler j (fun b => term b h)) hvel
  have hUone : U 1 = T := funext fun b => by simp [U]
  simp_rw [covarianceSeries_term,term_ofFn,Submodule.coe_sum]
  rw [hUone] at hsum
  change HasSum _ (velocity (fun t : ℝ => t^(d j) • T d f) 1).val at hsum
  rwa [dilation_velocity] at hsum

theorem posterior_partial_sum (he : Screen e) (hh : Homogeneous q)
    {S : ℕ → Finset Site} (hS : S = cubes.box ∨ ∃ i, S = puncture i)
    {h : Series ι (regular hk)} (h₀ : term 0 h = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)} (hT : Predicts (weight_box e h h₀) S T)
    (j : ι) (f : regular hk) (d : ι →₀ ℕ) :
    HasSum (fun x => (term d (covarianceSeries T hh f x (seriesPartial j h))).val)
      (term d (seriesPartial j (ofFn fun b => T b f))).val := by
  let a := Finsupp.single j 1
  have hle : a ≤ d+a := le_add_self
  have hs := posterior_euler_sum he hh hS h₀ hT j f (d+a)
  have hpoint (x : Site) :
      term (d+a) (covarianceSeries T hh f x (ofFn (rowEuler j (fun b => term b h)))) =
        term d (covarianceSeries T hh f x (seriesPartial j h)) := by
    rw [euler_series_eq j h,(covarianceSeries T hh f x).map_smul,term_X,
      ite_eq_left hle,add_tsub_cancel_right]
  have htarget : rowEuler j (fun b => T b f) (d+a) =
      term d (seriesPartial j (ofFn fun b => T b f)) := by
    rw [rowEuler,seriesPartial,term_ofFn,term_ofFn,Finsupp.add_apply]
    simp [a,Nat.cast_add]
  simpa only [hpoint,htarget] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
