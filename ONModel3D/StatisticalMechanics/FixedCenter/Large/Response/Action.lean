module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Source
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import ONModel3D.StatisticalMechanics.LeeYang.Result

/-! The homogeneous field on a finite quotient of the lattice, as an
exponent on the product of spheres. The transverse row sum equals the
magnetization, and it bounds the variance of the total longitudinal spin,
uniform-phase-diagram/ordering/power.md, lines 41–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram LayerBridge.Capacity
open QuantumFieldTheory.SpinField.Critical.Activation (total fieldLaw fieldState fieldFactor
  continuous_total integral_fieldLaw stationary_fieldLaw fieldFactor_pos)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type}

theorem continuous_spin_coord (x : T) (k : Fin N) :
    Continuous fun σ : T → Spin N => (σ x).val k :=
  (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem total_eq [Fintype T] (e : Fin N) (σ : T → Spin N) :
    total e σ = projection (fun _ => 1) e σ := by
  simp [total, projection]

variable [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) (e : Fin N) (h : ℝ)

/-- The exchange energy with a homogeneous field along `e`. -/
def tilt (σ : T → Spin N) : ℝ := action β p σ + h * total e σ

/-- The magnetization per site along the field. -/
def level : ℝ := magnetization (fieldState β p e h) e

theorem exchange_eq (σ : T → Spin N) :
    exchange Prod.fst (target p) (fun _ => β) σ = action β p σ := by
  rw [exchange, Fintype.sum_prod_type, action, torusEnergy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; rfl

theorem tilt_eq_field :
    tilt β p e h = LayerBridge.Capacity.field Prod.fst (target p) (fun _ => β) e (fun _ => 1) 0 h 0 0 := by
  funext σ
  simp [tilt, LayerBridge.Capacity.field, exchange_eq, total_eq]

theorem continuous_action : Continuous (action (N := N) β p) :=
  (continuous_torusEnergy N p).const_mul β

theorem continuous_tilt : Continuous (tilt β p e h) :=
  (continuous_action β p).add ((continuous_total e T).const_mul h)

theorem integral_fieldLaw_eq_mean (F : (T → Spin N) → ℝ) :
    (∫ η, F η ∂(fieldLaw β p e h).toMeasure) = mean (tilt β p e h) F := by
  have hk (G : (T → Spin N) → ℝ) : (∫ η, G η * Real.exp (h * total e η)
      ∂(torusLaw N β p).toMeasure) =
        (∫ η, G η * Real.exp (tilt β p e h η) ∂spinProduct N T) / torusPartition N β p := by
    rw [integral_torusLaw]
    congr 1
    refine integral_congr_ae (.of_forall fun η => ?_)
    simp only [tilt, action, torusWeight, mul_assoc, ← Real.exp_add]
    ring_nf
  have h1 := hk (fun _ => 1)
  simp only [one_mul] at h1
  rw [integral_fieldLaw, hk, fieldFactor, h1,
    div_div_div_cancel_right₀ (torusPartition_pos N β p).ne']
  rfl

theorem mean_shift {F : (T → Spin N) → ℝ} (hF : Continuous F) (a : T) :
    mean (tilt β p e h) (fun σ => F (torusShift a σ)) = mean (tilt β p e h) F := by
  rw [← integral_fieldLaw_eq_mean, ← integral_fieldLaw_eq_mean]
  exact (stationary_fieldLaw β p e h).integral_shift a hF

theorem mean_coord (x : T) (k : Fin N) :
    mean (tilt β p e h) (fun σ => (σ x).val k) =
      mean (tilt β p e h) (fun σ => (σ 0).val k) := by
  have := mean_shift β p e h (continuous_spin_coord (0 : T) k) x
  simpa only [torusShift, add_zero] using this

theorem mean_level (x : T) : mean (tilt β p e h) (fun σ => (σ x).val e) = level β p e h := by
  have hc : Continuous fun σ : SpinConfiguration N => (σ 0).val e :=
    (EuclideanSpace.proj e).continuous.comp (continuous_spin N 0)
  rw [mean_coord, level, magnetization_apply, fieldState, integral_periodLaw p _ hc,
    integral_fieldLaw_eq_mean]
  simp [extendPeriod]

theorem mean_total : mean (tilt β p e h) (total e) = Fintype.card T * level β p e h := by
  rw [← integral_fieldLaw_eq_mean, QuantumFieldTheory.SpinField.Critical.Activation.integral_total]
  rfl

variable {e h} {a : Fin N}

theorem changes_tilt (ha : a ≠ e) :
    Changes a e (fun _ => 1) (tilt β p e h) (fun σ => h * total a σ) := by
  rw [tilt_eq_field]
  have := changes_global (U := 0) Prod.fst (target p) (fun _ => β) ha (fun _ : T => 1) 0 h 0
    (fun _ _ _ => rfl)
  simpa only [total_eq, zero_mul, add_zero] using this

theorem mean_transverse_total (ha : a ≠ e) (hh : h ≠ 0) :
    mean (tilt β p e h) (total a) = 0 := by
  have := mean_derivative_zero (continuous_tilt β p e h) ((continuous_total a T).const_mul h)
    (changes_tilt β p ha)
  rw [mean_const_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hh

/-- The row sum of the transverse two-point function. -/
theorem ward (ha : a ≠ e) (hh : h ≠ 0) (x : T) :
    h * mean (tilt β p e h) (fun σ => (σ x).val a * total a σ) = level β p e h := by
  classical
  have hs (k : Fin N) (σ : T → Spin N) :
      projection (fun i => 1 * (Pi.single x (1:ℝ) : T → ℝ) i) k σ = (σ x).val k := by
    simp [projection, Pi.single_apply]
  have hs' (k : Fin N) (σ : T → Spin N) :
      projection (Pi.single x (1:ℝ) : T → ℝ) k σ = (σ x).val k := by
    simp [projection, Pi.single_apply]
  have hc := changes_transverse (a := a) (j := e) ha (fun _ : T => 1) (Pi.single x (1:ℝ))
  simp only [hs] at hc
  rw [show projection (Pi.single x (1:ℝ) : T → ℝ) a = fun σ => (σ x).val a from
    funext (hs' a)] at hc
  have := change_mean (continuous_tilt β p e h) ((continuous_total a T).const_mul h)
    (continuous_spin_coord x a) (continuous_spin_coord x e).neg (changes_tilt β p ha) hc
  change mean _ (fun σ : T → Spin N => -(σ x).val e) = _ at this
  rw [mean_neg, mean_level, neg_inj, covariance_scale, covariance,
    mean_transverse_total β p ha hh, mul_zero, sub_zero] at this
  exact this.symm

theorem covariance_total_transverse (ha : a ≠ e) (hh : 0 < h) :
    covariance (tilt β p e h) (total a) (total a) =
      Fintype.card T * (level β p e h / h) := by
  have hc (x : T) : Continuous fun σ : T → Spin N => (σ x).val a * total a σ :=
    (continuous_spin_coord x a).mul (continuous_total a T)
  have hm : mean (tilt β p e h) (fun σ => total a σ * total a σ) =
      ∑ x, mean (tilt β p e h) (fun σ => (σ x).val a * total a σ) := by
    simp only [← integral_fieldLaw_eq_mean]
    rw [← integral_finsetSum _ fun x _ =>
      (hc x).integrable_of_hasCompactSupport (.of_compactSpace _)]
    simp only [← Finset.sum_mul]
    rfl
  rw [covariance, mean_transverse_total β p ha hh.ne', mul_zero, sub_zero, hm]
  rw [Finset.sum_congr rfl fun x _ => (eq_div_iff hh.ne').mpr
    ((mul_comm _ _).trans (ward β p ha hh.ne' x))]
  simp

theorem tilt_eq_potential (h : ℝ) (ha : a ≠ e) :
    (fun σ : T → Spin N => linearField a (fun _ k => if k = e then h else 0) σ +
      (∑ b : T × Fin 3, β * ⟪(σ b.1).val, (σ (target p b)).val⟫_ℝ) -
        ∑ i : T, ∑ k : Fin N, 0 * (bias i k σ)^2) = tilt β p e h := by
  classical
  funext σ
  have hl : linearField a (fun _ k => if k = e then h else 0) σ = h * total e σ := by
    simp only [linearField, total, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single e]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hk
      exact absurd (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ e⟩) hk
  have hx := exchange_eq (N := N) β p σ
  rw [exchange] at hx
  simp only [zero_mul, Finset.sum_const_zero, sub_zero]
  rw [hl, hx, tilt, add_comm]

/-- The susceptibility is at most the transverse one. -/
theorem variance_total_le (hβ : 0 ≤ β) (ha : a ≠ e) (hh : 0 < h) :
    covariance (tilt β p e h) (total e) (total e) ≤
      Fintype.card T * (level β p e h / h) := by
  classical
  have := abs_covariance_le (I := T) (a := a) (j := e) (f := fun _ => 1) (g := fun _ => 1)
    Prod.fst (target p) (J := fun _ => β) (fun _ => hβ) (fun _ k => if k = e then h else 0)
    (A := fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => rfl) ha (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  dsimp only at this
  rw [tilt_eq_potential β p h ha] at this
  rw [show (projection (fun _ : T => (1:ℝ)) e) = total (N := N) e from
      funext fun σ => (total_eq e σ).symm,
    show (projection (fun _ : T => (1:ℝ)) a) = total (N := N) a from
      funext fun σ => (total_eq a σ).symm] at this
  exact ((le_abs_self _).trans this).trans_eq (covariance_total_transverse β p ha hh)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
