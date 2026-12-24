module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus
import Mathlib.Tactic

/-! The two inputs of the angle integration. Positivity of the twisted
partition functions comes from the current expansion, and the exponential
moment of the windows from the comparison with a Gaussian record,
uniform-phase-diagram/center/enlarge.md, lines 33–60. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory Filter PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Matrix

variable {N : ℕ+} {i j a e : Fin N} {β : ℝ}

theorem ratioPositive (hβ : 0 ≤ β) (h : i ≠ j) : RatioPositive N β i j := fun T _ _ p t => by
  have h1 := Plane.one_le_ratio (N := N) (u := Prod.fst) (v := target p) (J := fun _ => β) h
    (fun _ => hβ) (Plane.visible_zero h) continuous_const t
  rw [Plane.energy_exchange, ← Plane.action_eq] at h1
  exact zero_lt_one.trans_le h1

/-- The retraction of the plane to the unit disc. -/
def retract (w : ℂ) : ℂ := ((max 1 ‖w‖)⁻¹ : ℝ) * w

theorem norm_retract_le (w : ℂ) : ‖retract w‖ ≤ 1 := by
  have hm : 0 < max 1 ‖w‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [retract, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
    inv_mul_le_one₀ hm]
  exact le_max_right _ _

theorem retract_eq {w : ℂ} (hw : ‖w‖ ≤ 1) : retract w = w := by
  rw [retract, max_eq_left hw, inv_one, Complex.ofReal_one, one_mul]

theorem continuous_retract : Continuous retract :=
  (Complex.continuous_ofReal.comp ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne')).mul continuous_id

/-- A continuous choice of a spin with a given projection to the plane. -/
def planeSpin (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) (w : ℂ) : Spin N :=
  ⟨assemble i j (EuclideanSpace.single ⟨a, hi, hj⟩ (Real.sqrt (1 - ‖retract w‖^2))) (retract w), by
    have h0 : 0 ≤ 1 - ‖retract w‖^2 :=
      sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_retract_le w))
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      assemble_norm_sq h, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h0]
    ring⟩

theorem planar_planeSpin (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    planar i j (planeSpin h hi hj w).val = w := by
  rw [planeSpin, planar_assemble h, retract_eq hw]

theorem continuous_planeSpin (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) :
    Continuous (planeSpin (N := N) h hi hj) := by
  apply Continuous.subtype_mk
  refine (continuous_assemble h).comp (Continuous.prodMk ?_ continuous_retract)
  have hr : Continuous fun w => Real.sqrt (1 - ‖retract w‖^2) :=
    (continuous_const.sub (continuous_retract.norm.pow 2)).sqrt
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    by_cases hk : k = ⟨a, hi, hj⟩
    · subst hk
      simpa using hr
    · simpa [Pi.single_eq_of_ne hk] using continuous_const)

variable {m : ℕ}

/-- A cube function as a function of the coordinates in the plane. -/
def coordinateReading (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) (F : (↥(cube m) → Spin N) → ℝ)
    (u : ↥(cube m) × Fin 2 → ℝ) : ℝ :=
  F fun y => planeSpin h hi hj ((u (y, 0) : ℂ) + Complex.I * (u (y, 1) : ℂ))

theorem continuous_coordinateReading (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j)
    {F : (↥(cube m) → Spin N) → ℝ} (hF : Continuous F) :
    Continuous (coordinateReading h hi hj F) :=
  hF.comp (continuous_pi fun y => (continuous_planeSpin h hi hj).comp (by fun_prop))

theorem coordinateReading_eq (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j)
    {F : (↥(cube m) → Spin N) → ℝ} (hF : PlaneReading i j F) (ω : ↥(cube m) → Spin N) :
    coordinateReading h hi hj F (fun y => (ω y.1).val (Window.axis i j y.2)) = F ω := by
  refine hF _ _ fun y => ?_
  have he : ((((ω y).val (Window.axis i j 0) : ℝ) : ℂ) +
      Complex.I * (((ω y).val (Window.axis i j 1) : ℝ) : ℂ)) = planar i j (ω y).val := by
    simp [Window.axis, planar]
  change planar i j (planeSpin h hi hj _).val = _
  rw [he]
  exact planar_planeSpin h hi hj (norm_planar_le h _)

theorem error_le_windowError (hm : 0 < m) {A s ς κ : ℝ} (hA : 0 < A) (hs : 0 < s) (hς : 0 < ς)
    (hκ : 0 < κ) :
    Window.error (cube m).card (s * A) ς (κ / 2) ≤ 2 * windowError m A s ς κ := by
  have hm3 : (0:ℝ) < (m:ℝ)^3 := by positivity
  have hq : 0 < Real.sqrt ((m:ℝ)^3) := Real.sqrt_pos.mpr hm3
  have hqq : Real.sqrt ((m:ℝ)^3) * Real.sqrt ((m:ℝ)^3) = (m:ℝ)^3 := Real.mul_self_sqrt hm3.le
  have hk : ((cube m).card : ℝ) = (m:ℝ)^3 := by rw [card_cube]; push_cast; rfl
  have e1 : (s * A * Real.sqrt ((m:ℝ)^3) * ς^2 + (s * A)^2) / (m:ℝ)^3 =
      s * A * ς^2 / Real.sqrt ((m:ℝ)^3) + s^2 * A^2 / (m:ℝ)^3 := by
    have key (q M : ℝ) (h1 : 0 < q) (h2 : q * q = M) :
        s * A * q * ς^2 / M = s * A * ς^2 / q := by
      subst h2
      field_simp
    rw [add_div, key _ _ hq hqq]
    ring
  have e2 : (κ / 2) ^ (126/125 : ℝ) ≤ κ ^ (126/125 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have e3 : s * A * (κ / 2) ^ (1/250 : ℝ) / (Real.sqrt ((m:ℝ)^3) * ς) ≤
      s * A * κ ^ (1/250 : ℝ) / (ς * Real.sqrt ((m:ℝ)^3)) := by
    rw [mul_comm ς]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have e4 : (s * A)^2 / ((m:ℝ)^3 * (ς^2 * (κ / 2))) = 2 * (s^2 * A^2 / ((m:ℝ)^3 * κ * ς^2)) := by
    field_simp
  have p1 : 0 ≤ s * A * ς^2 / Real.sqrt ((m:ℝ)^3) := by positivity
  have p2 : 0 ≤ s^2 * A^2 / (m:ℝ)^3 := by positivity
  have p3 : 0 ≤ κ ^ (126/125 : ℝ) := by positivity
  have p4 : 0 ≤ s * A * κ ^ (1/250 : ℝ) / (ς * Real.sqrt ((m:ℝ)^3)) := by positivity
  rw [Window.error, hk, e1, e4, windowError]
  linarith

/-- The window estimate in the form used by the angle integration. -/
theorem windowBound (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (h : i ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (hV : ∀ (c : Covering) (n : ℕ), Window.WaveVariance β (c.map n) i j e) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR : Window.FieldResponse β e C₀) : WindowBound N β i j := by
  classical
  obtain ⟨K, hK, hb⟩ := Window.exists_window_bound hN hβ hz h hei hej hV hC₀ hR
  refine ⟨64 + 2 * K, by positivity, ?_⟩
  intro c m Θ _ Y A s ς κ hm hA hs hς hς1 hκ hκ1 hc cY pY bY ε hε
  have hne : (cube m).Nonempty := Finset.card_pos.mp (by rw [card_cube]; positivity)
  have hsA : 0 < s * A := mul_pos hs hA
  let Z (θ : Θ) := coordinateReading h hei hej (Y θ)
  have cZ (θ) : Continuous (Z θ) := continuous_coordinateReading h hei hej (cY θ)
  have h1 := hb c (cube m) hne Z cZ A hA (fun θ u _ => bY θ _) s ς (κ / 2) hs.le hς hς1
    (by positivity) (by linarith) (by nlinarith [mul_pos hK hsA]) (ε / 2) (by positivity)
  have h2 : ∀ᶠ n in atTop, ∀ θ, refer N β m (Y θ) ≤
      mean (action (N := N) β (c.map n)) (fun σ => Y θ (σ ∘ chart (c.map n) m 0)) + ε / (2 * s) := by
    rw [eventually_all]
    intro θ
    have hp : 0 < ε / (2 * s) := by positivity
    exact ((tendsto_mean_cube hβ hz c m (cY θ)).eventually
      (eventually_gt_nhds (by linarith : refer N β m (Y θ) - ε / (2 * s) < refer N β m (Y θ)))).mono
        fun n hn => by linarith
  filter_upwards [h1, h2] with n g1 g2 P τ hP
  let T := c.Cell n
  let p := c.map n
  have hval (x : T) (σ : T → Spin N) : Z (τ x) (Window.windowReading p i j (cube m) x σ) =
      Y (τ x) (σ ∘ chart p m x) := coordinateReading_eq h hei hej (pY (τ x)) (σ ∘ chart p m x)
  have hloc (θ : Θ) : (∫ ω, Z θ (Window.localPlane i j (cube m) ω) ∂(isotropicState N β).toMeasure) =
      refer N β m (Y θ) :=
    integral_congr_ae (ae_of_all _ fun ω => coordinateReading_eq h hei hej (pY θ) fun y => ω y.val)
  have g3 : mean (action (N := N) β p) (fun σ => Real.exp (s * ∑ x ∈ P,
      (Y (τ x) (σ ∘ chart p m x) - refer N β m (Y (τ x))))) ≤
      Real.exp (Fintype.card T * (K * Window.error (cube m).card (s * A) ς (κ / 2) + ε / 2)) := by
    refine le_of_eq_of_le (congrArg _ (funext fun σ => ?_)) (g1 P τ hP)
    refine congrArg (fun z => Real.exp (s * z)) (Finset.sum_congr rfl fun x _ => ?_)
    exact (congrArg₂ (fun a b => a - b) (hval x σ) (hloc (τ x))).symm
  let S := ∑ x ∈ P, refer N β m (Y (τ x))
  let F (σ : T → Spin N) := Real.exp (s * ∑ x ∈ P, Y (τ x) (σ ∘ chart p m x))
  have cx (x : T) : Continuous fun σ : T → Spin N => Y (τ x) (σ ∘ chart p m x) :=
    (cY (τ x)).comp (continuous_pi fun y => continuous_apply (chart p m x y))
  have cE : Continuous fun σ : T → Spin N => s * ∑ x ∈ P, Y (τ x) (σ ∘ chart p m x) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => cx x)
  have hW := continuous_action (N := N) β p
  have hsplit : mean (action (N := N) β p) F = Real.exp (s * S) *
      mean (action (N := N) β p) (fun σ => Real.exp (s * ∑ x ∈ P,
        (Y (τ x) (σ ∘ chart p m x) - refer N β m (Y (τ x))))) := by
    rw [← mean_mul_left]
    refine congrArg _ (funext fun σ => ?_)
    rw [← Real.exp_add, Finset.sum_sub_distrib]
    refine congrArg Real.exp ?_
    simp only [S]
    ring
  have hpos : 0 < mean (action (N := N) β p) F := by
    refine div_pos ?_ (LeeYang.partition_pos hW)
    simp only [F, ← Real.exp_add]
    exact integral_exp_pos ((cE.add hW).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hle : mean (action (N := N) β p) F ≤ Real.exp (s * S) *
      Real.exp (Fintype.card T * (K * Window.error (cube m).card (s * A) ς (κ / 2) + ε / 2)) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left g3 (Real.exp_pos _).le
  have hlog := Real.log_le_log hpos hle
  rw [← Real.exp_add, Real.log_exp] at hlog
  have hS : S ≤ (∑ x ∈ P, mean (action (N := N) β p) fun σ => Y (τ x) (σ ∘ chart p m x)) +
      Fintype.card T * (ε / (2 * s)) := by
    have hq : S ≤ ∑ x ∈ P, ((mean (action (N := N) β p) fun σ => Y (τ x) (σ ∘ chart p m x)) +
        ε / (2 * s)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have := g2 (τ x)
      rw [mean_chart p m (cY (τ x)) 0] at this
      rwa [mean_chart p m (cY (τ x)) x]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hq
    refine hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact_mod_cast Finset.card_le_univ P
  have hsS := mul_le_mul_of_nonneg_left hS hs.le
  have herr := mul_le_mul_of_nonneg_left (error_le_windowError hm hA hs hς hκ) hK.le
  have hw0 : 0 ≤ windowError m A s ς κ := by unfold windowError; positivity
  have hT : (0:ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  refine hlog.trans ?_
  have hx : s * (Fintype.card T * (ε / (2 * s))) = Fintype.card T * (ε / 2) := by field_simp
  have hy := mul_le_mul_of_nonneg_left (add_le_add_right herr (ε / 2)) hT
  have hz' : (Fintype.card T : ℝ) * (K * (2 * windowError m A s ς κ) + ε / 2) +
      Fintype.card T * (ε / 2) ≤ Fintype.card T * ((64 + 2 * K) * windowError m A s ς κ + ε) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hT
    linarith
  rw [mul_add, hx] at hsS
  linarith

/-- Every exponent below `2/567` admits a loss. -/
theorem exists_admissible {p : ℝ} (hp : 0 < p) (h : p < 2/567) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Admissible p ε := by
  refine ⟨min (p / 2) ((1/126 - 9/4 * p) / 4), lt_min (by linarith) (by linarith),
    fun ε h0 h1 => ⟨h0, ?_, ?_⟩⟩
  · linarith [h1.trans (min_le_left _ _)]
  · linarith [h1.trans (min_le_right _ _)]

/-- The angle integration with the window estimate inserted. The variance
bound and the response to a small field remain as inputs. -/
theorem exists_angle_bound (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (h : i ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (hV : ∀ (c : Covering) (n : ℕ), Window.WaveVariance β (c.map n) i j e) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR : Window.FieldResponse β e C₀) {p ε : ℝ} (A : Admissible p ε) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ →
      ∃ hd : 1 ≤ collar p ε t, collar p ε t ≤ width p t ∧
        (∀ v, v ⬝ᵥ (prediction N β h (width p t) (collar p ε t) hd *ᵥ v) ≤ β * (v ⬝ᵥ v)) ∧
        (prediction N β h (width p t) (collar p ε t) hd).trace ≤ C * (width p t * t ^ (-ε)) ∧
        ∀ (c : Covering) (r : ℕ) [NeZero r] (a : Site × Fin 3 → ℝ), (∀ e, |a e| ≤ 1) →
          Periodic r a → ∀ᶠ n in atTop,
            torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) a e) ≤
              t^2 / 2 * Fintype.card (c.Cell n) * (((r:ℝ)^3)⁻¹ * (∑ θ : Fin 3 → ZMod r,
                cubeForm N β h (width p t) (collar p ε t) hd a (lift r θ)) + C * t ^ (ε / 2)) :=
  torusGain_le (windowBound hN hβ hz h hei hej hV hC₀ hR) (ratioPositive hβ.le h) h hβ hz A

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
