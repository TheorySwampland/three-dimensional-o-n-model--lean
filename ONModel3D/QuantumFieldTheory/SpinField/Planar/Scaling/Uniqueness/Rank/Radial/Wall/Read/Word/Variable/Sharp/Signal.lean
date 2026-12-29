module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximate the true inner predictor at the rounded radius in the
unit of the original moving source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Bond (Observable width ball)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (Approximation predicted_smul vector_smul nested)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active stage stage_approximation)
open Thermal.Bond.Single.History.Moment (DX)
open Read.Sharp (index late radius_le price price_pos half)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {n : ℕ} {t : Spacing} {X : Observable}

def signal (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) (X : Observable) : Observable :=
  ⟨fun σ => resample betaChi (ball ((index t n:ℝ)/16)) X σ / DX ν X (width 1 n),
    (continuous_resample betaChi (ball ((index t n:ℝ)/16)) X).div_const _⟩

theorem signal_eq (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) (X : Observable) :
    signal ν t n X = (DX ν X (width 1 n))⁻¹ •
      (⟨_,continuous_resample betaChi (ball ((index t n:ℝ)/16)) X⟩ : Observable) :=
  ContinuousMap.ext fun _ => div_eq_inv_mul _ _

theorem prediction (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) (X : Observable) :
    ‖predicted ν (width 1 (index t n)) (signal ν t n X)‖ = ratio ν t n X := by
  have ht : (index t n:ℝ)/16 ≤ width 1 (index t n) := by
    unfold width
    linarith only [Nat.cast_nonneg (α := ℝ) (index t n)]
  have hn : 0 ≤ DX ν X (width 1 n) := norm_nonneg _
  rw [signal_eq,predicted_smul,nested ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn)]
  exact (div_eq_inv_mul _ _).symm

theorem sample_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {F : Thermal.Bond.Test} (hn : 0 < n)
    (hF : Outside ((half t).val/4) F) :
    ⟪vector ν (signal ν t n X),Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ =
      ⟪original ν n X,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ := by
  let a := (index t n:ℝ)/(4*n)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : width a n = (index t n:ℝ)/16 := by
    unfold width a
    field_simp
    ring
  have hst : a ≤ (half t).val := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    change (index t n:ℝ) ≤ t.val/2 * (4*n)
    have h₁ := radius_le t n
    unfold width at h₁
    nlinarith only [h₁,show 0 < t.val from t.property,hp]
  have ho := Outer.outside (div_le_div_of_nonneg_right hst (by norm_num : (0:ℝ) ≤ 4)) hF
  rw [signal_eq,vector_smul,original,real_inner_smul_left,real_inner_smul_left]
  exact congrArg (_ * ·) ((congrArg (fun b =>
    ⟪predicted ν b X,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ) he).symm.trans
      (Barrier.orthogonal hν hS f hn ho X))

private theorem stage_eq (h : 0 < DX ν X (width 1 (index t n)))
    (h' : 0 < DX ν X (width 1 n)) :
    signal ν t n X = ratio ν t n X • stage ν (index t n) X := by
  ext σ
  simp only [signal,ratio,stage,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul]
  field_simp [h.ne',h'.ne']

variable {p : Ultrafilter ℕ} {u r : ℕ → ℕ} {X₀ : ℕ → Observable} {ρ K M : ℝ}

theorem approximate (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hr : ρ < 3) (hK : 0 < K) (hM : 0 < M) (ht : t.val ≤ 1)
    (hu : Tendsto u (p : Filter ℕ) atTop) (hs : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X₀ i)) :
    Approximation ν (fun i => index t (u i)) p (fun i => signal ν t (u i) (X₀ i)) := by
  let L := price t ρ M
  have hL : 0 < L := price_pos t ρ hM
  have hn := (late t hu).eventually (eventually_ge_atTop 4)
  have hmesh := rounded_mesh t hm
  have ha' := (ha.and hn).mono fun _ hi => rounded hν hρ hM ht hi.2 hi.1
  have hc := stage_approximation hν hρ hr hK hL hs hmesh ha'
  intro ε hε
  obtain ⟨c,hc',G,hG⟩ := hc _ (div_pos hε hL)
  let q i := ratio ν t (u i) (X₀ i)
  refine ⟨L*c,mul_pos hL hc',fun i => (q i/L) • G i,?_⟩
  filter_upwards [ha,ha',hn,hG,hs.eventually_gt_atTop 0,hmesh 4] with i hi hj hn' h₂ hr' hroom
  have hroom' : (r i:ℝ) ≤ width 1 (index t (u i)) := by
    have hh : (4:ℝ)*r i ≤ index t (u i) := by exact_mod_cast hroom
    unfold width
    linarith only [hh]
  have hα := ratio_nonneg ν t (u i) (X₀ i)
  have hβ : q i ≤ L := ratio_bound hρ hK hM ht hn' hr' hroom' hi
  refine ⟨⟨((q i/L) • G i).continuous.measurable,fun σ => ?_⟩,?_,?_⟩
  · rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (div_nonneg hα hL.le)]
    exact (mul_le_of_le_one_right (div_nonneg hα hL.le) (h₂.1.2 σ)).trans
      ((div_le_one hL).mpr hβ)
  · intro σ τ he
    exact congrArg ((q i/L) • ·) (h₂.2.1 he)
  rw [stage_eq (hj.pos hK hL hr') (hi.pos hK hM hr'),vector_smul,vector_smul,smul_smul,
    show L*c*(q i/L) = q i*c by field_simp, mul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hα]
  exact (mul_le_mul hβ h₂.2.2 (norm_nonneg _) hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp
end
