module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Survive.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Select

/-! Transfer the cone estimate and marked comparison on one panel
to the next unnormalized mass of the actual experiment. No positive
lower bound on the external row is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter Height Bridge
open Height.Wave hiding Table
open Height.Experiment
open Long (delay markCost)
open Long.Stage (Guard Closes envelope factor)
open Long.Layer (Fast)
open Long.Margin (bulk)
open Bridge.Prediction (region)
open Stage (allowance slice)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {d A C ξ ε ρ θ V c U R : ℝ} {u j ℓ M B : ℕ}

namespace Layer

variable {p : Layer} {W : Table → ℝ≥0∞} {S : Arrival}

theorem tested_eq (p : Layer) (S : Arrival) (hw : Measurable W) (j : ℕ) :
    p.tested S W j = row S.graph S.q S.a (S.panel p.s.v)
      (fun b w => ∫⁻ ω, W ω * p.flag S.loc j ω (S.loc b) w ∂law) := by
  rw [tested]
  simp_rw [test_one]
  exact weigh S (f := fun b w ω => p.flag S.loc j ω (S.loc b) w) hw
    (fun b w => p.flag_measurable S.loc j (S.loc b) w) _

theorem tested_le (p : Layer) (S : Arrival) (hw : Measurable W) (j : ℕ) :
    p.tested S W j ≤ (∫⁻ ω, W ω ∂law) * row S.graph S.q S.a (S.panel p.s.v) 1 := by
  rw [tested,← lintegral_mul_const _ hw]
  refine lintegral_mono fun ω => mul_le_mul_right ?_ _
  rw [test_one]
  exact Finset.sum_le_sum fun _ _ => tsum_le_tsum fun _ => mul_le_mul_left (flag_le ..) _

end Layer

namespace Schedule

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (s : Schedule I E) {i : ℕ} (P : Site → I) (hi : i < s.l.length)

def reading (j : ℕ) : (s.stage i hi).Reading :=
  fun x e q => (s.layer i hi x).tested ((s.stage i hi).probe P x e.val.2 q)
    ((s.stage i hi).prior x e) j

theorem reading_eq (j : ℕ) (x : I) (e : (s.stage i hi).Ticket x) (q : I → ℝ) :
    s.reading P hi j x e q = row s.graph q e.val.2 ((s.stage i hi).panel x)
      (fun b w => ∫⁻ ω, (s.stage i hi).prior x e ω *
        (s.layer i hi x).flag s.loc j ω (s.loc b) w ∂law) :=
  (s.layer i hi x).tested_eq ((s.stage i hi).probe P x e.val.2 q)
    ((s.valid hi).known_prior x e) j

theorem known (j : ℕ) : (s.stage i hi).Known (s.reading P hi j) := by
  intro x e
  simp_rw [s.reading_eq P hi]
  exact row_measurable _ _ _ _

theorem last_le (hl : s.l[i].long = true) :
    (s.stage i hi).mix (s.stage i hi).passRow ≤
      (s.stage i hi).mix (s.reading P hi s.k) := by
  let z := s.stage i hi
  refine Stage.mix_mono (s.valid hi) fun x _ e q _ => ?_
  rw [s.reading_eq]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (z.targets_subset x)
    (fun _ _ _ => zero_le))
  refine Finset.sum_le_sum fun b hb => tsum_le_tsum fun w => mul_le_mul_left ?_ _
  refine lintegral_mono fun ω => ?_
  by_cases he : ω ∈ (s.stage i hi).screens (s.stage i hi).s b w
  · rw [Set.indicator_of_mem he,s.relax hi hl hb he,mul_one]
  rw [Set.indicator_of_notMem he]
  exact zero_le

theorem coarse (hf : (s.stage i hi).Full d) (hd : 0 < d) (j : ℕ) :
    (s.stage i hi).mix (s.reading P hi j) ≤ ENNReal.ofReal (1/d) * (s.stage i hi).incoming := by
  let z := s.stage i hi
  rw [(s.valid hi).incoming_eq,← Stage.mix_scale z.known_start]
  refine Stage.mix_mono (s.valid hi) fun x hx e q hq => ?_
  refine ((s.layer i hi x).tested_le (z.probe P x e.val.2 q)
    ((s.valid hi).known_prior x e) j).trans ?_
  rw [Stage.startRow,mul_left_comm (ENNReal.ofReal (1/d))]
  exact mul_le_mul_right (hf.row_le hd hx hq e.val.2) _

/-- A positive row meets the chart comparisons. This is imposed only
at positive radii of the actual entrance mixture. -/
def Interior (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ R : ℝ) (B M : ℕ) (r : Arrival.Demand) :=
  ∀ x ∈ s.ends, ∀ (a : I) q, (s.stage i hi).Fresh x q →
    s.loc a ∉ region (s.loc x) (M*2^s.l[i].v) →
    let S := (s.stage i hi).probe P x a q
    0 < S.row s.l[i].v → S.Ready M s.l[i].v ∧ S.Wide r s.l[i].v ∧
      (s.layer i hi x).Rate S ν ρ R B

variable {r : Arrival.Demand}

theorem escaped {x : I} {q : I → ℝ} (hx : x ∈ s.ends) (hq : (s.stage i hi).Fresh x q)
    (e : (s.stage i hi).Ticket x) (hν : IsFreeBoundaryState betaChi ν)
    (hV : 0 ≤ V) (hθ : 0 < θ) (hA : 0 ≤ A) (hd : 0 < d)
    (hf : (s.stage i hi).Full d) (hl : s.l[i].long = true) (hℓ : ℓ ≤ j)
    (hg : Arrival.Good ν ρ θ M r s.l[i].v (j-ℓ) V c A)
    (hs : ((s.stage i hi).probe P x e.val.2 q).Ready M s.l[i].v)
    (hw : ((s.stage i hi).probe P x e.val.2 q).Wide r s.l[i].v) :
    let z := s.stage i hi
    (s.layer i hi x).escaped (z.probe P x e.val.2 q) ν V c j ℓ (z.prior x e) ≤
      ENNReal.ofReal (A/d) * z.startRow x e q +
      ENNReal.ofReal (1/(θ*bulk ν s.l[i].v)) * z.lossRow ν ρ x e q := by
  intro z
  let S := z.probe P x e.val.2 q
  let W := ∫⁻ ω, z.prior x e ω ∂law
  have hrow : ENNReal.ofReal (S.row s.l[i].v) ≤
      ENNReal.ofReal (1/d) * row z.graph q e.val.2 (z.targets x) 1 := by
    have ht := hf.row_le hd hx hq e.val.2
    rw [Marked.row_one _ _ _ _ hq.1] at ht
    exact ht
  refine (hg.escaped hν hV hθ (s.layer_valid hi hl x) hℓ rfl hs hw
    ((s.valid hi).known_prior x e)).trans ?_
  change W * (ENNReal.ofReal (A * S.row s.l[i].v) +
    ENNReal.ofReal (1/(θ * bulk ν s.l[i].v)) * S.loss ν ρ s.l[i].v) ≤ _
  rw [ENNReal.ofReal_mul hA]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hrow _) le_rfl) _).trans_eq ?_
  rw [← mul_assoc (ENNReal.ofReal A),← ENNReal.ofReal_mul hA,mul_one_div,mul_add,
    mul_left_comm W,mul_left_comm W]
  rfl

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem ready (hl : s.l[i].long = true) (h : Guard s.K s.δ c s.k₀ s.k s.J B u ℓ)
    (hu : u + s.k ≤ s.l[i].v) (x : I) :
    (s.layer i hi x).Ready c B u ℓ := by
  have hh : s.l[i].u + s.k = s.l[i].v := (s.layer_valid hi hl x).length
  refine ⟨s.layer_valid hi hl x,h.high,h.low,?_,h.gap,h.layer,
    show u ≤ s.l[i].u by omega,h.width,h.delay⟩
  simpa only [Layer.drift,layer,error,hl,ite_true] using h.drift

variable {σ : ℝ}

theorem step (hν : IsFreeBoundaryState betaChi ν) (hg : Growth (dyadicLog (boxSum ν)) C)
    (hξ : 0 ≤ ξ) (hA : 0 < A) (hd : 0 < d) (hθ : 0 < θ)
    (hV : 0 ≤ V) (hU : 0 ≤ U) (hσ : 0 ≤ σ) (hR : 0 < R)
    (hM : 16 ≤ M) (hB : 1 ≤ B)
    (h : Guard s.K s.δ c s.k₀ s.k s.J B u (delay ξ s.k))
    (hclose : Closes (boxSum ν) (envelope (2*A/d) d C)
      (factor s.K s.δ R σ V U u) ξ ε s.τ s.k)
    (hfast : Fast ν σ U ε s.k s.l[i].v)
    (hgood : ∀ m ≤ s.k, 3 ≤ m →
      Arrival.Good ν ρ θ M r s.l[i].v m V c (A * slice ν s.l[i].v ξ m))
    (hs : (s.stage i hi).Separated M)
    (hf : (s.stage i hi).Full d)
    (hloss : (s.stage i hi).Recovered ν ρ (allowance A d θ C s.k))
    (hw : s.Interior P hi ν σ R B M r)
    (hl : s.l[i].long = true) (hu : u + s.k ≤ s.l[i].v) :
    s.mass (i+1) ≤ ENNReal.ofReal (Long.cost ν s.τ s.k s.l[i]) * s.mass i := by
  let z := s.stage i hi
  obtain ⟨h₁,h₂⟩ := s.at_mass hi
  rw [← h₁,← h₂]
  refine Stage.finish (ρ := ρ) (s.valid hi) hs hν hg hξ hA hd hθ rfl
    (s.layer_valid hi hl s.start).length hclose hloss (s.known P hi)
    (s.last_le P hi hl) (s.coarse P hi hf hd) ?_
  intro j hj he x hx e q hq ho
  let S := z.probe P x e.val.2 q
  let p := s.layer i hi x
  have hW : p.Old (z.prior x e) :=
    ⟨(s.valid hi).known_prior x e,fun n _ => s.old hi x e n⟩
  by_cases hpos : 0 < S.row s.l[i].v
  · obtain ⟨hs,hw,hRate⟩ := hw x hx e.val.2 q hq ho hpos
    have hℓ : delay ξ s.k ≤ j := by omega
    have hin : p.Inner S := ⟨rfl,hs.mono hM⟩
    have ha := (s.ready hi hl h hu x).pay hν hB hin hV hσ hR hRate hU hfast hW hj hℓ
    refine ha.trans (add_le_add ?_ le_rfl)
    exact s.escaped P hi hx hq e hν hV hθ
      (mul_pos hA (Stage.slice_pos hν ..)).le hd hf hl hℓ
      (hgood _ ((Nat.sub_le _ _).trans hj) (by omega)) hs hw
  refine (p.tested_le S hW.1 j).trans ?_
  have heq : row S.graph S.q S.a (S.panel p.s.v) 1 = ENNReal.ofReal (S.row s.l[i].v) :=
    Marked.row_one _ _ _ _ hq.1
  rw [heq,ENNReal.ofReal_of_nonpos (le_of_not_gt hpos),mul_zero]
  exact zero_le

end Schedule
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
