module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mark
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Expectations of an input with several marks. The limit of small scales
exists at separate marks, uniformly in their positions, and it is continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ}

/-- An input near a cluster law together with its limit functional and with
the stress tensor of the law. -/
structure Scene (hν : IsFreeBoundaryState betaChi ν) (s : System Q Δ)
    (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)) (W : Fin 3 → Fin 3 → Table) (κ M δ : ℝ)
    (m : Mesh ν F p Q R₀) (X : ℕ → Observable) (U : Ultrafilter ℕ) (K : ℝ) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  raw : IsRawField F
  probe : p ≠ 0
  measured : Measured ν F p
  cluster : Q ∈ clusterLaws ν F p
  scales : Scales Q Δ
  dimension : 0 ≤ Δ
  size : 0 < R₀
  stress : Stress s T
  templates : Templates hν F p s T W κ M δ
  carrier : Carrier hν m X U K Λ

variable {hν : IsFreeBoundaryState betaChi ν} (S : Scene hν s T W κ M δ m X U K Λ)

include S

/-- Marks change little under small shifts, uniformly at small scales. -/
theorem Scene.shift {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) : ∀ᶠ q : Point 2 × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, ∀ μ : Mark,
    Priced hν F p Q (place q.1 (seed Δ W q.2 μ) - seed Δ W q.2 μ) ρ η := by
  obtain ⟨M₁,h₀,hM₁,hh₀,hspin⟩ := spin_shift hν S.raw S.probe S.measured S.cluster S.scales s S.dimension hρ
  obtain ⟨B,hB,haxis⟩ := scaled_axis S.templates S.cluster hρ
  obtain ⟨hκ,_,_,hδ⟩ := S.templates.size
  have h₁ : Tendsto (fun q : Point 2 × ℝ => ‖q.1‖) (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have := (continuous_norm.tendsto (0 : Point 2)).comp (tendsto_fst (f := 𝓝 (0 : Point 2)) (g := 𝓝[>] (0:ℝ)))
    rwa [norm_zero] at this
  have h₂ : Tendsto (fun q : Point 2 × ℝ => q.2) (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
    (tendsto_snd (f := 𝓝 (0 : Point 2)) (g := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ q : Point 2 × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, 0 < q.2 :=
    (tendsto_snd (f := 𝓝 (0 : Point 2)) (g := 𝓝[>] (0:ℝ))).eventually self_mem_nhdsWithin
  have h₃ : Tendsto (fun q : Point 2 × ℝ => M₁*‖q.1‖^(1/2:ℝ)) (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have := (h₁.rpow_const (p := (1/2:ℝ)) (Or.inr (by norm_num))).const_mul M₁
    rwa [Real.zero_rpow (by norm_num),mul_zero] at this
  let f (q : Point 2 × ℝ) := max q.2 (‖q.1‖/κ)
  have hf : Tendsto f (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have := h₂.max (h₁.div_const κ)
    rwa [zero_div,max_self] at this
  have h₄ : Tendsto (fun q => 3*(B*(f q^δ + f q))) (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have := (((hf.rpow_const (p := δ) (Or.inr hδ.le)).add hf).const_mul B).const_mul 3
    rwa [Real.zero_rpow hδ.ne',add_zero,mul_zero,mul_zero] at this
  have hκρ : 0 < κ*ρ/64 := by positivity
  filter_upwards [hpos,h₁.eventually_le_const hh₀,h₃.eventually_le_const hη,h₄.eventually_le_const hη,
    h₂.eventually_le_const (show 0 < ρ/64 by positivity),h₁.eventually_le_const hκρ,
    h₁.eventually_lt_const (show 0 < ρ/16 by positivity)] with q he hq₁ hq₂ hq₃ hq₄ hq₅ hq₆ μ
  cases μ with
  | inl l =>
    change Priced hν F p Q (place q.1 (MvPolynomial.X (l,0)) - MvPolynomial.X (l,0)) ρ η
    rw [place_leg,zero_add]
    exact (hspin l q.1 hq₁).mono hq₂
  | inr j =>
    let P := scaled Δ q.2 (W j.1 j.2)
    have hc (i : Fin 3) : |q.1 i| ≤ ‖q.1‖ := norm_le_pi_norm q.1 i
    have hn (i : Fin 3) (r : ℝ) : ‖r • (axis i : Point 2)‖ = |r| := by
      rw [norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs]
    have hmon {r : ℝ} (hr : r ≤ ‖q.1‖) : B*((max q.2 (r/κ))^δ + max q.2 (r/κ)) ≤ B*(f q^δ + f q) := by
      have h₅ : max q.2 (r/κ) ≤ f q := max_le_max le_rfl (div_le_div_of_nonneg_right hr hκ.le)
      have h₆ : 0 ≤ max q.2 (r/κ) := he.le.trans (le_max_left _ _)
      have h₇ := Real.rpow_le_rpow h₆ h₅ hδ.le
      gcongr
    have hstep (i : Fin 3) (v : Point 2) (hv : ‖v‖ < ρ/8) :
        Priced hν F p Q (place (v + q.1 i • axis i) P - place v P) ρ (B*(f q^δ + f q)) := by
      rcases le_total 0 (q.1 i) with h | h
      · have h₅ : q.1 i ≤ ‖q.1‖ := (le_abs_self _).trans (hc i)
        exact (haxis j.1 j.2 i q.2 (q.1 i) v he hq₄ h (h₅.trans hq₅) (by linarith only [hv,hρ])).mono (hmon h₅)
      · have h₅ : -q.1 i ≤ ‖q.1‖ := (neg_le_abs _).trans (hc i)
        have h₆ := (haxis j.1 j.2 i q.2 (-q.1 i) (v + q.1 i • axis i) he hq₄ (neg_nonneg.mpr h) (h₅.trans hq₅) (by
          have h₇ := norm_add_le v (q.1 i • axis i)
          rw [hn] at h₇
          linarith only [h₇,hv,hc i,hq₆,hρ])).smul (-1)
        have h₇ : v + q.1 i • (axis i : Point 2) + (-q.1 i) • axis i = v := by rw [neg_smul,add_neg_cancel_right]
        rw [h₇,neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] at h₆
        exact h₆.mono (hmon h₅)
    have hs₀ := hstep 0 0 (by rw [norm_zero]; positivity)
    have hs₁ := hstep 1 (0 + q.1 0 • axis 0) (by
      rw [zero_add,hn]
      linarith only [hc 0,hq₆,hρ])
    have hs₂ := hstep 2 (0 + q.1 0 • axis 0 + q.1 1 • axis 1) (by
      have h₇ := norm_add_le (q.1 0 • (axis 0 : Point 2)) (q.1 1 • axis 1)
      rw [hn,hn] at h₇
      rw [zero_add]
      linarith only [h₇,hc 0,hc 1,hq₆])
    have hsum := (hs₀.add hs₁).add hs₂
    have h₆ : 0 + q.1 0 • axis 0 + q.1 1 • axis 1 + q.1 2 • axis 2 = q.1 := by
      funext k
      fin_cases k <;> simp [axis]
    have h₇ : place (0 : Point 2) P = P := push_id (scaled_ball S.templates j.1 j.2 (ρ := ρ) he
      (by linarith only [hq₄,hρ])) (fun x _ => add_zero x) fun _ _ => rfl
    rw [h₆] at hsum
    have h₈ : place (0 + q.1 0 • axis 0) P - place 0 P + (place (0 + q.1 0 • axis 0 + q.1 1 • axis 1) P -
        place (0 + q.1 0 • axis 0) P) + (place q.1 P - place (0 + q.1 0 • axis 0 + q.1 1 • axis 1) P) =
        place q.1 P - P := by
      rw [h₇]
      abel
    rw [h₈] at hsum
    exact hsum.mono ((le_of_eq (by ring)).trans hq₃)

/-- Small changes of all marks in the price change the expectation little. -/
theorem Scene.swap {I : Type*} {l : Filter I} {n : ℕ} {x₀ : Config 2 n} {ρ A : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x₀ i) (x₀ j)) (hfar : ∀ i, 10*(R₀+ρ) < ‖x₀ i‖) (hA : 0 ≤ A)
    {T₁ T₂ : I → Fin n → Table} (h₁ : ∀ᶠ a in l, ∀ k, T₁ a k ∈ Clean (ball 0 ρ))
    (h₂ : ∀ᶠ a in l, ∀ k, T₂ a k ∈ Clean (ball 0 ρ) ∧ Priced hν F p Q (T₂ a k) ρ A)
    (h₃ : ∀ η > (0:ℝ), ∀ᶠ a in l, ∀ k, Priced hν F p Q (T₁ a k - T₂ a k) ρ η) :
    Tendsto (fun a => Λ (∏ k, place (x₀ k) (T₁ a k)) - Λ (∏ k, place (x₀ k) (T₂ a k))) l (𝓝 0) := by
  classical
  have hK : 0 ≤ K := zero_le_one.trans S.carrier.size
  let D := (2:ℝ)^n * (K^(n+1) * (1+A)^n)
  have hD : 0 ≤ D := by unfold D; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min 1 (ε/(D+1)/2)
  have hη : 0 < η := lt_min one_pos (by positivity)
  filter_upwards [h₁,h₂,h₃ η hη] with a h₄ h₅ h₆
  let V (P : Finset (Fin n)) (k : Fin n) : Table := if k ∈ P then T₁ a k - T₂ a k else T₂ a k
  have hexp : Λ (∏ k, place (x₀ k) (T₁ a k)) = ∑ P ∈ Finset.univ.powerset, Λ (∏ k, place (x₀ k) (V P k)) := by
    rw [← map_sum]
    congr 1
    have h₇ : ∏ k, place (x₀ k) (T₁ a k) = ∏ k, (place (x₀ k) (T₁ a k - T₂ a k) + place (x₀ k) (T₂ a k)) :=
      Finset.prod_congr rfl fun k _ => by rw [← map_add,sub_add_cancel]
    rw [h₇,Finset.prod_add]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h₈ (k) : place (x₀ k) (V P k) = if k ∈ P then place (x₀ k) (T₁ a k - T₂ a k) else place (x₀ k) (T₂ a k) :=
      apply_ite _ _ _ _
    simp only [h₈]
    rw [Finset.prod_ite]
    refine congrArg₂ (· * ·) (Finset.prod_congr ?_ fun _ _ => rfl) (Finset.prod_congr ?_ fun _ _ => rfl)
    · ext k; simp
    · ext k; simp
  have hempty : Λ (∏ k, place (x₀ k) (V ∅ k)) = Λ (∏ k, place (x₀ k) (T₂ a k)) := by
    exact congrArg Λ (Finset.prod_congr rfl fun k _ => congrArg _ (ite_eq_right (Finset.notMem_empty k)))
  have hterm (P : Finset (Fin n)) (hP : P.Nonempty) : |Λ (∏ k, place (x₀ k) (V P k))| ≤ K^(n+1) * (η * (1+A)^n) := by
    refine (S.carrier.bound (ρ := fun _ => ρ) (M := fun k => if k ∈ P then η else A)
      ⟨fun _ => hρ,fun k => ?_,hsep,hfar⟩ fun k => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · unfold V
      split_ifs
      · exact Submodule.sub_mem _ (h₄ k) (h₅ k).1
      · exact (h₅ k).1
    · unfold V
      split_ifs
      · exact h₆ k
      · exact (h₅ k).2
    · obtain ⟨k,hk⟩ := hP
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),ite_eq_left hk]
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      have h₇ : ∏ j ∈ Finset.univ.erase k, (if j ∈ P then η else A) ≤ ∏ _j ∈ Finset.univ.erase k, (1+A) := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
        · split_ifs
          · exact hη.le
          · exact hA
        · split_ifs
          · linarith only [min_le_left 1 (ε/(D+1)/2),hA]
          · linarith only
      refine h₇.trans ?_
      rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,Fintype.card_fin]
      exact pow_le_pow_right₀ (by linarith only [hA]) (Nat.sub_le _ _)
  have hsplit : Λ (∏ k, place (x₀ k) (T₁ a k)) - Λ (∏ k, place (x₀ k) (T₂ a k)) =
      ∑ P ∈ Finset.univ.powerset.erase ∅, Λ (∏ k, place (x₀ k) (V P k)) := by
    rw [hexp,← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ),hempty,add_sub_cancel_left]
  rw [dist_zero_right,hsplit]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun P hP =>
    hterm P (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hP))).trans_lt ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (((Finset.univ : Finset (Fin n)).powerset.erase ∅).card : ℝ) ≤ 2^n := by
    have h₇ := Finset.card_erase_le (s := (Finset.univ : Finset (Fin n)).powerset) (a := ∅)
    rw [Finset.card_powerset,Finset.card_univ,Fintype.card_fin] at h₇
    exact_mod_cast h₇
  have h₈ : η ≤ ε/(D+1)/2 := min_le_right _ _
  have h₉ : η*(D+1) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right h₈ (by positivity)).trans (le_of_eq ?_)
    field_simp
  calc
    _ ≤ 2^n * (K^(n+1) * (η * (1+A)^n)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = η*D := by unfold D; ring
    _ < ε := by linarith only [h₉,hη,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
