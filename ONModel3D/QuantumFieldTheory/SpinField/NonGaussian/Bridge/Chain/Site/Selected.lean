module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Average

/-! Select one site on every graph. All deficits of independent chains vanish behind every shape and behind the ring at this site, while the shapes and rings themselves stay bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {l : Filter ι} {U : Ultrafilter ι}

theorem chains_top {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
    (a ψ b : I → ℝ) (α m : ℕ) : chains g a ψ b α m 1 ≠ ∞ := by
  rw [chains_share g zero_le_one]
  exact ENNReal.mul_ne_top (Z_top g 1) (share_top fun _ _ => ENNReal.ofReal_ne_top)

theorem rings_top {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
    (χ ψ : I → ℝ) : rings g χ ψ (Z g) 1 ≠ ∞ := by
  refine ENNReal.sum_ne_top.mpr fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  obtain ⟨c,hc,hh⟩ := capped_ring g x (ψ := ψ)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (Z_top g 1)) (hh 1 zero_le_one le_rfl)

namespace Place
variable (A : Place P) (n : ℕ)

/-- The scaled value of f behind the ring at x. -/
def orbit (f : (A.I → ℝ) → ℝ≥0∞) (x : A.I) : ℝ≥0∞ := ENNReal.ofReal (A.double x) *
  (act (ring A.graph x (A.marks n)) (fun r => Z A.graph r * f r) 1 / Z A.graph 1)

theorem orbit_average (f : (A.I → ℝ) → ℝ≥0∞) : ∑ x, A.odds x * A.orbit n f x =
    rings A.graph A.centre (A.marks n) (fun r => Z A.graph r * f r) 1 / Z A.graph 1 := by
  rw [rings,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [odds,orbit,← mul_assoc,← ENNReal.ofReal_mul (A.weight_nonneg x),div_eq_mul_inv,mul_assoc]
  rfl

theorem orbit_dip (α m : ℕ) : ∑ x, A.odds x * A.orbit n (A.dip n α m) x ≤
    after (A.full n) (α+m) fun r => spent (A.full n).V 1 r^m *
      hollow A.graph A.centre (A.marks n) r := by
  have h := rings_exchange A.graph A.centre (A.marks n) A.w A.w α m (rings_top _ _ _)
    (chains_top _ _ _ _ _ _)
  rw [orbit_average]
  change rings A.graph A.centre (A.marks n) (gap A.graph A.w (A.marks n) A.w α m) 1 / _ ≤ _
  rw [h]
  refine ENNReal.div_le_div_right ((A.chains_below n α m
    ((measurable_Z A.graph).mul (hollow_continuous ..).measurable)).trans_eq ?_) _
  exact congrArg (fun G => iterate _ _ G _) (funext fun r => mul_left_comm ..)
end Place

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ}

/-- One site on every graph at which all errors vanish and all values stay bounded. -/
theorem Regular.sites (h : Regular A C D U) : ∃ x : ∀ i, (A i).I,
    (∀ i, 0 < (A i).weight (x i)) ∧
    (∀ t n α m, Tendsto (fun i => (A i).view n t ((A i).dip n α m) (x i)) U (𝓝 0)) ∧
    (∀ n α m, Tendsto (fun i => (A i).orbit n ((A i).dip n α m) (x i)) U (𝓝 0)) ∧
    (∀ t n, ∃ B : ℝ, ∀ᶠ i in U, (A i).view n t (fun _ => 1) (x i) ≤ ENNReal.ofReal B) ∧
    ∀ n, ∃ B : ℝ, ∀ᶠ i in U, (A i).orbit n (fun _ => 1) (x i) ≤ ENNReal.ofReal B := by
  let K := Option Shape × ℕ × ℕ × ℕ
  let E (k : K) (i : ι) (x : (A i).I) : ℝ≥0∞ := match k with
    | (some t,n,α,m) => (A i).view n t ((A i).dip n α m) x
    | (none,n,α,m) => (A i).orbit n ((A i).dip n α m) x
  let B (k : K) (i : ι) (x : (A i).I) : ℝ≥0∞ := match k with
    | (some t,n,_,_) => (A i).view n t (fun _ => 1) x
    | (none,n,_,_) => (A i).orbit n (fun _ => 1) x
  have hπ (i : ι) : ∑ x, (A i).odds x = 1 := by
    simp only [Place.odds]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (A i).weight_nonneg x,h.mass i,ENNReal.ofReal_one]
  have hE (k : K) : Tendsto (fun i => ∑ x, (A i).odds x * E k i x) U (𝓝 0) := by
    obtain ⟨t|t,n,α,m⟩ := k
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h.fade_rings n (α+m) m) (fun _ => zero_le) fun i => (A i).orbit_dip n α m
    · have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (max D 1)) (h.fade n α m t.order)
        (.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hz
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le)
        fun i => (A i).view_average n (h.site_le i) t (deficit_continuous ..).measurable
  have hB (k : K) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ i in U, ∑ x, (A i).odds x * B k i x ≤ C := by
    obtain ⟨t|t,n,α,m⟩ := k
    · obtain ⟨C,_,hC⟩ := h.rings_bound n
      refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,hC.mono fun i hi => ?_⟩
      refine ((A i).orbit_average n fun _ => 1).trans_le ?_
      simpa only [mul_one] using hi
    · obtain ⟨C,hC⟩ := after_bound (h.full n) 1 t.order
      refine ⟨ENNReal.ofReal (max D 1) * ENNReal.ofReal C,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,hC.mono fun i hi => ?_⟩
      refine ((A i).view_average n (h.site_le i) t (f := fun _ => 1) measurable_const).trans ?_
      simpa only [mul_one] using mul_le_mul_right hi _
  obtain ⟨x,h₀,h₁,h₂⟩ := choose_sites (fun i => (A i).odds) hπ E B hE hB
  have hr {f : ι → ℝ≥0∞} (hf : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ i in U, f i ≤ C) :
      ∃ B : ℝ, ∀ᶠ i in U, f i ≤ ENNReal.ofReal B := by
    obtain ⟨C,hC,hc⟩ := hf
    exact ⟨C.toReal,by rwa [ENNReal.ofReal_toReal hC]⟩
  exact ⟨x,fun i => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (h₀ i)),
    fun t n α m => h₁ (some t,n,α,m),fun n α m => h₁ (none,n,α,m),
    fun t n => hr (h₂ (some t,n,0,0)),fun n => hr (h₂ (none,n,0,0))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
