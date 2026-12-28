module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-!
# From bounded mirror decay to absolute prediction decay

Peel off one bounded scalar reading at a time. The exponent is
unchanged because at each step the residual has an extra factor
of one half in the target units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Mesh.Grid (centered)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ProbabilityTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

variable {p C M U A : ℝ} {k b : ℕ}

private theorem base_le (hp : 0 < p) (hA : 0 < A) (hc : A * ((k : ℝ)*b)^p ≤ C)
    (hs : 0 < s) (hr : s < k*(b*r)) :
    A ≤ C * ((r : ℝ)/s)^p := by
  have h : 1 ≤ ((k : ℝ)*b*((r : ℝ)/s))^p := by
    refine Real.one_le_rpow ?_ hp.le
    rw [← mul_div_assoc, one_le_div (Nat.cast_pos.mpr hs), mul_assoc]
    exact_mod_cast hr.le
  have he := le_mul_of_one_le_right hA.le h
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc (by positivity))

private theorem step_le (hb : 0 < b) (hc : 2*U*M*(b:ℝ)^p ≤ C) {m : ℝ} (hm : 0 ≤ m) :
    U * (((b*r:ℕ):ℝ)/s)^p * (M*m) +
      C * (((b*r:ℕ):ℝ)/s)^p * ((2*(b:ℝ)^p)⁻¹*m) ≤ C * ((r:ℝ)/s)^p * m := by
  have hb' : 0 < (b:ℝ)^p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hb) _
  rw [Nat.cast_mul, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((r:ℝ)/s)^p*m by positivity)
  have h2 : (b:ℝ)^p * (2*(b:ℝ)^p)⁻¹ = 1/2 := by field_simp
  linarith only [he, congrArg (fun x => C * ((r:ℝ)/s)^p * m * x) h2]

private theorem scalar_sub (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    IsScalarProbe (X-Y) := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hX.combination hY 1 (-1)

private theorem subtract {S : Set Site} (hX : DependsOn X S) (hY : DependsOn Y S) :
    DependsOn (X-Y) S := fun _ _ h => congrArg₂ (· - ·) (hX h) (hY h)

private theorem iterate (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hA : 0 < A) (hC : 0 < C) (hk : 9 ≤ k) (hb : 16 ≤ b)
    (hc : A * ((k : ℝ)*b)^p ≤ C) (hc' : 2*U*M*(b:ℝ)^p ≤ C)
    (hbase : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8*r < s → mirror ν X s ≤ A * prediction X r)
    (hstep : ScalarStep b M p)
    {R : ℕ} (hR : 0 < R)
    (hbound : ∀ r : ℕ, R ≤ r → ∀ X : Observable, IsScalarProbe X →
      DependsOn X (box r : Set Site) → ∀ W : ℝ, (∀ σ, |X σ| ≤ W) →
      ∀ s : ℕ, k*r ≤ s → mirror ν (centered ν X) s ≤ U * ((r : ℝ)/s)^p * W)
    (s : ℕ) :
    ∀ r : ℕ, R ≤ r → k*r ≤ s → ∀ X : Observable, IsScalarProbe X →
      DependsOn X (box r : Set Site) →
      mirror ν (centered ν X) s ≤ C * ((r : ℝ)/s)^p * prediction X r := by
  suffices ∀ d r : ℕ, s-r = d → R ≤ r → k*r ≤ s → ∀ X : Observable, IsScalarProbe X →
      DependsOn X (box r : Set Site) →
      mirror ν (centered ν X) s ≤ C * ((r : ℝ)/s)^p * prediction X r from
    fun r => this (s-r) r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd hr hs X hX hl
    have hr' := hR.trans_le hr
    have h8 : 8*r < s := (Nat.mul_lt_mul_of_pos_right (by omega : 8 < k) hr').trans_le hs
    have hx := inBox_bounded ν hX.bounded hl
    by_cases h : s < k*(b*r)
    · exact (centered_le hν hx (by omega)).trans
        ((hbase r hr' X hX.bounded.1 hx.memLp hl s h8).trans
          (mul_le_mul_of_nonneg_right (base_le hp hA hc (by omega) h) (prediction_nonneg X r)))
    have hkr := le_of_not_gt h
    have hbr : r < b*r := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) hr'
    have hbs := (Nat.le_mul_of_pos_left (b*r) (by omega : 0 < k)).trans hkr
    obtain ⟨Y, hY, hD, hW, hres⟩ := hstep r hr' X hX hl
    have hl' := subtract (hx.enlarge hbr.le).dependsOn hD
    have hd' : s - b*r < d := by omega
    have hz := ih (s-b*r) hd' (b*r) rfl (hr.trans hbr.le) hkr _ (scalar_sub hX hY) hl'
    have hy := hbound _ (hr.trans hbr.le) Y hY hD _ hW s hkr
    have he := centered_add ν hY.bounded (scalar_sub hX hY).bounded
    rw [show Y + (X-Y) = X by abel] at he
    rw [he]
    have h₁ := (inBox_bounded ν hY.bounded hD).centered
    have h₂ := (inBox_bounded ν (scalar_sub hX hY).bounded hl').centered
    refine (Shell.mirror_add_le hν h₁.measurable h₁.memLp h₁.dependsOn h₂.measurable h₂.memLp
      h₂.dependsOn hbs).trans ?_
    exact (add_le_add hy (hz.trans (mul_le_mul_of_nonneg_left hres (by positivity)))).trans
      (step_le (by omega) hc' (prediction_nonneg X r))

theorem EvenBounded.to_gain (h : EvenBounded ν (1+p) U)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hp : 0 < p) (hU : 0 < U) (hb : 16 ≤ b) (hM : 0 < M) (hstep : ScalarStep b M (1+p)) :
    ∃ C : ℝ, 0 < C ∧ EvenGain ν p C := by
  obtain ⟨j, h⟩ := h
  obtain ⟨A, hA, hbase⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  let k := max j 9
  let C := max (A * ((k : ℝ)*b)^(1+p)) (2*U*M*(b:ℝ)^(1+p))
  have hC : 0 < C := (show 0 < 2*U*M*(b:ℝ)^(1+p) by positivity).trans_le (le_max_right _ _)
  have hk : 9 ≤ k := le_max_right _ _
  have hh := iterate hν (by positivity : 0 < 1+p) hA hC hk hb (le_max_left _ _)
    (le_max_right _ _) hbase hstep (hR R le_rfl).2
    (fun r hr X hX hD W hW s hs =>
      (hR r hr).1 X hX hD W hW s ((Nat.mul_le_mul_right r (le_max_left j 9)).trans hs))
  refine ⟨C, hC, k, ?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr X hx hi hz s hs
  have hr' := (hR r hr).2
  have h₁ := tendsto_centered_cut hν hx
    ((Nat.le_mul_of_pos_left r (by omega : 0 < k)).trans hs) hz
  have h₂ := Shell.tendsto_prediction_cut hν hx.measurable (hx.memLp.integrable (by norm_num))
    hx.dependsOn hr' le_rfl
  refine le_of_tendsto_of_tendsto h₁ (h₂.const_mul (C*((r:ℝ)/s)^(1+p))) (.of_forall fun n => ?_)
  exact hh s r hr hs _ ⟨orbitCut_bounded hx.measurable n, ⟨r, orbitCut_dependsOn hx.dependsOn n⟩,
    hi.orbitCut n⟩ (orbitCut_dependsOn hx.dependsOn n)

theorem EvenBounded.gain_of_power (h : EvenBounded ν (1+p) U)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hp : 0 < p) (hU : 0 < U) {σ K : ℝ} (hw : WallGate.Thin.PowerOne σ C K)
    (hσ : 1+p < 2*σ) : ∃ A : ℝ, 0 < A ∧ EvenGain ν p A := by
  obtain ⟨b, hb, M, hM, hs⟩ := scalarStep_of_power ht hw (by linarith : 0 < σ) hσ
  exact h.to_gain hν ht hp hU hb hM hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
