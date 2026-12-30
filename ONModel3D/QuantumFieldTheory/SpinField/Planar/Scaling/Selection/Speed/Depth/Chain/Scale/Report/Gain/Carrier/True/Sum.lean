module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-site differences of the logarithmic weights converge to the
sum over all translates of the limit vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Recovery.Letter (Sensor)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

theorem whole_limit {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ), δ ≤ δ₀ →
      ∀ (hh : Homogeneous p) {V : Hilbert p},
      Tendsto (fun R => h.vector (rung P (fun _ => 0) R)) atTop (𝓝 V) → ∀ i : Site,
      Tendsto (fun N => Layer.difference p i (whole p N) -
        ∑ u ∈ box (4*(N/64)), Layer.difference p i (translate hh u V)) atTop (𝓝 0) := by
  obtain ⟨δ₁,hδ₁,hnear⟩ := near_cell hν
  obtain ⟨δ₂,hδ₂,hfar⟩ := far_cell hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ L p P κ δ h hδ hh V hV i
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  obtain ⟨m,hm⟩ := (eventually_subset_box {i}).exists
  have hi : i ∈ box m := hm (mem_singleton_self i)
  obtain ⟨K₁,hK₁,c₁,hc₁,h₁⟩ := hnear h e₁ hh hV
  obtain ⟨K₂,hK₂,c₂,hc₂,h₂⟩ := hfar h e₂ hi
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  let D := Layer.difference p i
  let l (N : ℕ) := (Hilbert.sample p h.entries_pos).localize (box N)
  let t (N : ℕ) := N/64
  let W (N : ℕ) (v : Site) := h.vector fun x => cut P x v fun _ => ((8*t N:ℕ):ℤ)
  let K := K₂ + 4096*(2*K₁+K₂)
  have ht : Tendsto t atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have hz : Tendsto (fun N => K*((1+((t N:ℕ):ℝ))^7*exp (-(c*(t N:ℕ))))) atTop (𝓝 0) := by
    simpa using ((power_vanish 7 hc).comp ht).const_mul K
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [ht.eventually (eventually_ge_atTop (m+16))] with N hN
  have ht₁ : 1 ≤ t N := by omega
  have hN' : 64*t N ≤ N := Nat.mul_div_le N 64
  have ht₀ : (0:ℝ) ≤ (t N:ℕ) := Nat.cast_nonneg _
  let q := (1+((t N:ℕ):ℝ))^4*exp (-(c*(t N:ℕ)))
  have hq : 0 ≤ q := by positivity
  have hq₁ : exp (-(c₁*(t N:ℕ))) ≤ q := by
    have hp : (1:ℝ) ≤ (1+((t N:ℕ):ℝ))^4 := one_le_pow₀ (by linarith only [ht₀])
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le hp)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₀)
  have hq₂ : (1+((t N:ℕ):ℝ))^4*exp (-(c₂*(t N:ℕ))) ≤ q := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) ht₀)
  obtain ⟨a₁,a₂⟩ := h₂ (t N) N (by omega) hN'
  have hloc (v : Site) (hv : v ∈ box (8*t N)) :
      Local (8*t N) fun x : Site → A => cut P x v fun _ => ((8*t N:ℕ):ℤ) :=
    local_cut h.positive h.floor h.one fun j =>
      ⟨((StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hv j).1,le_rfl⟩
  have hsum : h.vector (fun x => load P x (box (8*t N))) = ∑ v ∈ box (8*t N), W N v := by
    rw [← h.vector_sum (box (8*t N)) hloc]
    exact congrArg h.vector (funext fun x => funext fun σ => load_cells P (8*t N) x σ)
  have hsub : box (4*t N) ⊆ box (8*t N) := Critical.Cut.box_subset (by omega)
  have he : D (whole p N) - ∑ u ∈ box (4*t N), D (translate hh u V) =
      D (whole p N - l N (h.vector fun x => load P x (box (8*t N)))) +
        (∑ v ∈ box (4*t N), D (l N (W N v) - translate hh v V) +
          ∑ v ∈ box (8*t N) \ box (4*t N), D (l N (W N v))) := by
    rw [hsum,map_sub,map_sum,map_sum,← sum_sdiff hsub]
    simp only [map_sub,sum_sub_distrib]
    abel
  have b₁ : ‖∑ v ∈ box (4*t N), D (l N (W N v) - translate hh v V)‖ ≤
      ((box (4*t N)).card:ℝ)*(2*K₁*q) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun v hv => ?_).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
    refine (difference_size i (h₁ (t N) N ht₁ hN' v hv)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₁ hK₁.le) zero_le_two
  have b₂ : ‖∑ v ∈ box (8*t N) \ box (4*t N), D (l N (W N v))‖ ≤
      ((box (8*t N) \ box (4*t N)).card:ℝ)*(K₂*q) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun v hv => ?_).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact (a₁ v hv hv').trans (mul_le_mul_of_nonneg_left hq₂ hK₂.le)
  have hcard : ((box (8*t N)).card:ℝ) ≤ 4096*(1+((t N:ℕ):ℝ))^3 := by
    rw [box_card]
    have h₃ : (2*(8*t N)+1)^3 ≤ (16*(1+t N))^3 := Nat.pow_le_pow_left (by omega) 3
    have h₄ : (((2*(8*t N)+1)^3 : ℕ):ℝ) ≤ ((16*(1+t N))^3 : ℕ) := by exact_mod_cast h₃
    refine h₄.trans_eq ?_
    push_cast
    ring
  have hcard₁ : ((box (4*t N)).card:ℝ) ≤ (box (8*t N)).card := by exact_mod_cast card_le_card hsub
  have hcard₂ : ((box (8*t N) \ box (4*t N)).card:ℝ) ≤ (box (8*t N)).card := by
    exact_mod_cast card_le_card sdiff_subset
  have hp₃ : (1:ℝ) ≤ (1+((t N:ℕ):ℝ))^3 := one_le_pow₀ (by linarith only [ht₀])
  change ‖D (whole p N) - ∑ u ∈ box (4*t N), D (translate hh u V)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (a₂.trans (mul_le_mul_of_nonneg_left hq₂ hK₂.le))
    ((norm_add_le _ _).trans (add_le_add b₁ b₂))).trans ?_)
  calc
    _ ≤ K₂*(((1+((t N:ℕ):ℝ))^3)*q) + (4096*(1+((t N:ℕ):ℝ))^3*(2*K₁*q) +
        4096*(1+((t N:ℕ):ℝ))^3*(K₂*q)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq hp₃) hK₂.le)
        (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (hcard₁.trans hcard) (by positivity)
      · exact mul_le_mul_of_nonneg_right (hcard₂.trans hcard) (by positivity)
    _ = _ := by
      unfold K q
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
