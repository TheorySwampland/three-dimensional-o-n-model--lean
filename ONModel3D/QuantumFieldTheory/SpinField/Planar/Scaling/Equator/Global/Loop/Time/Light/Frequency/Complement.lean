module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Powers
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative
import Mathlib.Tactic.Positivity

/-! # Transfer filters on the orthogonal complement of the regular space -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex
open scoped Topology InnerProductSpace

/-- On the orthogonal complement of the regular space, the transfer filter acts
by the limit of its scalar probe at positive infinity. -/
theorem on_complement {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] (A : ∀ i, E i →L[ℂ] E i)
    (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {V : Ultrafilter ι} (hr' : Tendsto r V atTop) (odd : Bool) {κ : ℝ} (hκ : 0 < κ)
    {n : ι → ℕ} (hnInf : Tendsto n V atTop)
    {x : Ultra.Space V E} (hx : x ∈ ((Energy.motion A hp hn hr).regular V)ᗮ) :
    Ultra.operator V (filters A hp hn r odd κ) x = last odd • x := by
  obtain ⟨y, rfl⟩ := Ultra.vector_surjective V (E := E) hnInf x
  have hproj := (Submodule.starProjection_apply_eq_zero_iff _).2 hx
  have hheat := (Energy.motion A hp hn hr).evolution_project V (z := I)
    (by simp) (Ultra.vector V y)
  rw [hproj, map_zero] at hheat
  have hpower := Energy.motion_power A hp hn hr hr' zero_lt_one
    (X := powers A hn r 1) (fun _ => rfl)
  rw [ofReal_one, one_mul] at hpower
  rw [hpower] at hheat
  have hdec : Tendsto (fun i => ‖(A i ^ ⌊r i⌋₊) (y.val i)‖) V (𝓝 0) := by
    have h := Ultra.norm_vector V (Ultra.act (powers A hn r 1) y)
    rw [← Ultra.operator_vector, ← hheat, norm_zero] at h
    convert h using 1
    funext i
    change ‖(A i ^ ⌊r i⌋₊) (y.val i)‖ = ‖(A i ^ Energy.ticks (r i) 1) (y.val i)‖
    rw [Energy.ticks, mul_one]
  let F := filters A hp hn r odd κ
  let d := Ultra.act F y - last odd • y
  have hdiff : Ultra.vector V d =
      Ultra.operator V F (Ultra.vector V y) - last odd • Ultra.vector V y := by
    dsimp only [d]
    rw [map_sub, map_smul, Ultra.operator_vector]
  change Ultra.operator V F (Ultra.vector V y) = last odd • Ultra.vector V y
  apply sub_eq_zero.mp
  rw [← hdiff]
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  have hdecay : Tendsto (fun i => Real.exp (-(order κ (r i) : ℝ))) V (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp ((order_limit hκ).comp hr')))
  have hprobe : Tendsto (fun t : ℝ => ‖probe odd t - last odd‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((probe_limit odd).sub (tendsto_const_nhds (x := last odd))).norm
  have hbound (ε : ℝ) (hε : 0 < ε) : ‖Ultra.vector V d‖ ≤ ε * ‖Ultra.vector V y‖ := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 (hprobe.eventually_le_const hε)
    let B := max b 0
    have hB : 0 ≤ B := le_max_right _ _
    have htail (t : ℝ) (ht : B ≤ t) : ‖probe odd t - last odd‖ ≤ ε :=
      hb t ((le_max_left _ _).trans ht)
    let C := (7 * (mass + 1) + ‖last odd‖) * Real.exp (8 * B / κ)
    have hεlim : Tendsto (fun i => ε + 6 * (mass + 1) * Real.exp (-(order κ (r i) : ℝ)))
        V (𝓝 ε) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := ε)).add (hdecay.const_mul (6 * (mass + 1)))
    have hlim : Tendsto (fun i =>
        (ε + 6 * (mass + 1) * Real.exp (-(order κ (r i) : ℝ))) * ‖y.val i‖ +
        C * ‖(A i ^ ⌊r i⌋₊) (y.val i)‖) V (𝓝 (ε * ‖Ultra.vector V y‖)) := by
      simpa only [mul_zero, add_zero] using
        (hεlim.mul (Ultra.norm_vector V y)).add (hdec.const_mul C)
    apply le_of_tendsto_of_tendsto (Ultra.norm_vector V d) hlim
    filter_upwards [hr'.eventually (eventually_ge_atTop (1 : ℝ)),
      hr'.eventually (eventually_ge_atTop (2 / κ)),
      hr'.eventually (eventually_ge_atTop (6 * B / κ))] with i hi hlarge hband
    have hlarge' : 2 ≤ κ * r i := by
      rw [mul_comm κ (r i)]
      exact (div_le_iff₀ hκ).mp hlarge
    have hband' : 6 * B ≤ κ * r i := by
      rw [mul_comm κ (r i)]
      exact (div_le_iff₀ hκ).mp hband
    exact aeval_test_tail (A i) (hp i) (hn i) odd hε.le hB htail hκ hi hlarge' hband' (y.val i)
  exact ge_of_tendsto' (by simpa only [zero_mul] using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖Ultra.vector V y‖)
    (fun k : ℕ => hbound (1 / ((k : ℝ) + 1)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
