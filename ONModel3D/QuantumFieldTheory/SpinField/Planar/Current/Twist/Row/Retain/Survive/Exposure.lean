module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Survive.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Exposure
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Mass

/-! Reindex the shells at a layer entrance along its original gradient.
A single damage tolerance works for all depths up to a prescribed bound.
Good arrivals pay the cone estimate, other arrivals pay their actual damage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open MeasureTheory Filter NonGaussian Bridge Height
open Height.Wave hiding Table
open Height.Experiment
open Long (rootMass)
open Long.Cone.State (place le_flat)
open scoped ENNReal Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : Layer} {S : Arrival}
  {V c A η ξ ρ ε : ℝ} {j ℓ M : ℕ} {W : Table → ℝ≥0∞}

namespace Arrival

variable {r : Demand}

def Good (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ ε : ℝ) (M : ℕ) (r : Demand)
    (v m : ℕ) (V c A : ℝ) : Prop :=
  ∀ S : Arrival, S.Ready M v → S.Wide r v → S.Small ν ρ v ε → ∀ e : Space, ‖e‖ = 1 →
    S.survive ν v V c m e ≤ ENNReal.ofReal (A * S.row v)

theorem SurvivalOn.range {P : ℕ → Prop} (h : SurvivalOn ν η ρ ξ M r V c A P)
    (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ v in atTop, P v → ∀ m ≤ k, 3 ≤ m →
      Good ν ρ ε M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) := by
  have hh (m : ℕ) : ∃ n : ℕ, 3 ≤ m → ∀ᶠ v in atTop, P v →
      Good ν ρ (1/((n:ℝ)+1)) M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) := by
    by_cases hm : 3 ≤ m
    · obtain ⟨n,hn⟩ := h m hm
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h => (hm h).elim⟩
  choose n hn using hh
  let l := (Finset.range (k+1)).sup n
  refine ⟨1/((l:ℝ)+1),by positivity,?_⟩
  have he : ∀ᶠ v in atTop, ∀ m ∈ Finset.range (k+1), 3 ≤ m → P v →
      Good ν ρ (1/((n m:ℝ)+1)) M r v m V c (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m)) := by
    refine (Filter.eventually_all_finset _).mpr fun m _ => ?_
    by_cases hm : 3 ≤ m
    · exact (hn m hm).mono fun v hv _ => hv
    exact .of_forall fun v h => (hm h).elim
  filter_upwards [he] with v hv hs m hm hm' S hS hw hl e hu
  have hr : m ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  refine hv m hr hm' hs S hS hw (hS.small_mono hν hl ?_) e hu
  have hc : (n m:ℝ) ≤ l := by exact_mod_cast Finset.le_sup (f := n) hr
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Arrival

namespace Layer

theorem shell_eq (hp : p.Valid) (S : Arrival) (c : ℝ) (t : ℕ) (ω : Table) (b : S.I) :
    p.shell S c t ω (S.loc b) = S.wedge p.s.v c t
      (Normal.direction (p.gradient ω)).val b := by
  ext y
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (cone.direction hp).mp (in_shell.mp h)⟩,
    fun h => in_shell.mpr ((cone.direction hp).mpr (Finset.mem_filter.mp h).2)⟩

theorem exposure_eq (hp : p.Valid) (S : Arrival) (hℓ : ℓ ≤ j) (V c : ℝ)
    (ω : Table) (b : S.I) (r : S.I → ℝ) :
    p.exposure S ν V c j ℓ ω b r = S.toll ν p.s.v V c (j-ℓ)
      (Normal.direction (p.gradient ω)).val b r := by
  change (∑ i ∈ Finset.Ico ℓ (j+1), _) = ∑ t ∈ Finset.range (j-ℓ+1), V * Marked.unitTime
    (S.wedge p.s.v c t (Normal.direction (p.gradient ω)).val b) (Long.Layer.unit ν p.s.v t) r
  refine Finset.sum_nbij' (fun i => j-i) (fun t => j-t) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro t ht
    rw [Finset.mem_range] at ht
    exact Finset.mem_Ico.mpr (by omega)
  · intro i hi
    rw [Finset.mem_Ico] at hi
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    omega
  intro i _
  rw [shell_eq hp S]

theorem ends_mem (ho : S.o = p.anchor) {b : S.I} (hb : b ∈ p.localEnds S) :
    b ∈ S.ends p.s.v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(le_flat _).trans ?_⟩
  rw [ho,show (4:ℝ) = 2*2 by norm_num]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i => ?_) zero_le_two
  have h₁ := (Finset.mem_filter.mp hb).2 i
  have h₂ := inside_cell p.s.v p.anchor i
  change ‖place p.s.v p.anchor (S.loc b) i‖ ≤ 2
  have hp : (0:ℝ) < 2^p.s.v := by positivity
  rw [Long.Cone.State.Arrival.place_flat,norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,Real.norm_eq_abs]
  have he : ((((S.loc b)-p.anchor) i : ℤ):ℝ) = (point (S.loc b) i - p.origin i) - (point p.anchor i - p.origin i) := by
    simp only [Pi.sub_apply,Int.cast_sub,point]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [size_zero]
  ring

theorem survival_le (hp : p.Valid) (hℓ : ℓ ≤ j) (V c : ℝ) (ho : S.o = p.anchor) (ω : Table) :
    p.survival S ν V c j ℓ ω ≤ S.survive ν p.s.v V c (j-ℓ)
      (Normal.direction (p.gradient ω)).val := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ends_mem ho hb)
    fun _ _ _ => zero_le).trans' (Finset.sum_le_sum fun b _ => le_of_eq ?_)
  refine congrArg (Marked.total _ S.q S.a b) (funext fun r => ?_)
  rw [damping,exposure_eq hp S hℓ]

theorem survival_row (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V)
    (h₀ : 0 ≤ S.q) (h₁ : S.q ≤ 1) (j ℓ : ℕ) (c : ℝ) (p : Layer) (ω : Table) :
    p.survival S ν V c j ℓ ω ≤ ENNReal.ofReal (S.row p.s.v) := by
  rw [Arrival.row,ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg _ _ _ _]
  refine (Finset.sum_le_sum fun b _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (S.panel p.s.v)) fun _ _ _ => zero_le)
  rw [Marked.law_total _ _ _ _ (p.measurable_damping S ν V c j ℓ ω b)]
  have hs : ∀ᵐ t ∂Marked.law S.graph S.q S.a b,
      p.damping S ν V c j ℓ ω b (t 0) ≤ 1 := by
    refine (Marked.law_bound _ _ _ h₀).mono fun t ht => ?_
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    refine Finset.sum_nonneg fun i _ => mul_nonneg hV (div_nonneg ?_ (Long.Layer.unit_pos hν _ _).le)
    exact Finset.sum_nonneg fun y _ => sub_nonneg.mpr ((ht.2.trans h₁) y)
  refine (lintegral_mono_ae hs).trans_eq ?_
  rw [lintegral_one]
  exact Marked.law_mass _ S.a b h₀

/-- The row bound still holds when the residual row vanishes. -/
theorem escaped_row (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V)
    (h₀ : 0 ≤ S.q) (h₁ : S.q ≤ 1) (j ℓ : ℕ) (c : ℝ) (p : Layer) (hW : Measurable W) :
    p.escaped S ν V c j ℓ W ≤
      (∫⁻ ω, W ω ∂Experiment.law) * ENNReal.ofReal (S.row p.s.v) := by
  rw [escaped,← lintegral_mul_const _ hW]
  exact lintegral_mono fun ω => mul_le_mul_right (survival_row hν hV h₀ h₁ j ℓ c p ω) _

end Layer

namespace Arrival

variable {r : Demand}

private theorem Good.point (h : Good ν ρ ε M r p.s.v (j-ℓ) V c A)
    (hp : p.Valid) (hℓ : ℓ ≤ j) (ho : S.o = p.anchor) (hs : S.Ready M p.s.v)
    (hw : S.Wide r p.s.v) (hl : S.Small ν ρ p.s.v ε) (ω : Table) :
    p.survival S ν V c j ℓ ω ≤ ENNReal.ofReal (A * S.row p.s.v) :=
  (Layer.survival_le hp hℓ V c ho ω).trans
    (h S hs hw hl _ (mem_sphere_zero_iff_norm.mp (Normal.direction _).property))

theorem Good.small (h : Good ν ρ ε M r p.s.v (j-ℓ) V c A)
    (hp : p.Valid) (hℓ : ℓ ≤ j) (ho : S.o = p.anchor) (hs : S.Ready M p.s.v)
    (hw : S.Wide r p.s.v) (hl : S.Small ν ρ p.s.v ε) (hW : Measurable W) :
    p.escaped S ν V c j ℓ W ≤
      (∫⁻ ω, W ω ∂Experiment.law) * ENNReal.ofReal (A * S.row p.s.v) := by
  rw [Layer.escaped,← lintegral_mul_const _ hW]
  exact lintegral_mono fun ω => mul_le_mul_right (h.point hp hℓ ho hs hw hl ω) _

theorem Good.pay (h : Good ν ρ ε M r p.s.v (j-ℓ) V c A)
    (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (hε : 0 < ε)
    (hp : p.Valid) (hℓ : ℓ ≤ j) (ho : S.o = p.anchor) (hs : S.Ready M p.s.v)
    (hw : S.Wide r p.s.v) (ω : Table) :
    p.survival S ν V c j ℓ ω ≤ ENNReal.ofReal (A * S.row p.s.v) +
      ENNReal.ofReal (1/(ε*Long.Margin.bulk ν p.s.v)) * S.loss ν ρ p.s.v := by
  by_cases hl : S.Small ν ρ p.s.v ε
  · exact (h.point hp hℓ ho hs hw hl ω).trans le_self_add
  have hr := Layer.survival_row hν hV hs.nonneg hs.upper j ℓ c p ω
  have hb := Long.Margin.bulk_pos hν p.s.v
  refine (hr.trans ?_).trans le_add_self
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (not_le.mp hl).le _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem Good.escaped (h : Good ν ρ ε M r p.s.v (j-ℓ) V c A)
    (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (hε : 0 < ε)
    (hp : p.Valid) (hℓ : ℓ ≤ j) (ho : S.o = p.anchor) (hs : S.Ready M p.s.v)
    (hw : S.Wide r p.s.v) (hW : Measurable W) :
    p.escaped S ν V c j ℓ W ≤ (∫⁻ ω, W ω ∂Experiment.law) *
      (ENNReal.ofReal (A * S.row p.s.v) +
        ENNReal.ofReal (1/(ε*Long.Margin.bulk ν p.s.v)) * S.loss ν ρ p.s.v) := by
  rw [Layer.escaped,← lintegral_mul_const _ hW]
  exact lintegral_mono fun ω => mul_le_mul_right (h.pay hν hV hε hp hℓ ho hs hw ω) _

end Arrival
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
