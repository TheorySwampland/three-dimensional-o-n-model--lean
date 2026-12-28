module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
public import Mathlib.Probability.ConditionalProbability

/-! Realize the formal probability columns by genuine conditional
laws of the stationary process. Every sufficiently large finite box
reads every requested coefficient exactly. In particular no global
analytic family of probability laws is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference MeasureTheory ProbabilityTheory Module Filter MvPowerSeries
open Meet.Reading (event project fiber measurable_event)
open scoped Topology Classical

variable {A ι : Type} [Fintype A] {p : Pattern A → MvPowerSeries ι ℝ}

def Projective (p : Pattern A → MvPowerSeries ι ℝ) : Prop :=
  ∀ {S T : Finset Site} (h : S ⊆ T) (x : ↥S → A),
    (∑ y : ↥T → A with project h y = x, p ⟨T,y⟩) = p ⟨S,x⟩

def weights (p : Pattern A → MvPowerSeries ι ℝ) (d : ι →₀ ℕ) (T : Finset Site) :
    Dual ℝ (Pattern A → ℝ) :=
  ∑ y : ↥T → A, coeff d (p ⟨T,y⟩) • LinearMap.proj ⟨T,y⟩

theorem weights_apply (d : ι →₀ ℕ) (T : Finset Site) (f : Pattern A → ℝ) :
    weights p d T f = ∑ y : ↥T → A, coeff d (p ⟨T,y⟩) * f ⟨T,y⟩ := by
  simp only [weights,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

variable [MeasurableSpace A] [MeasurableSingletonClass A] {c : ℕ}
    {K : Channel c A} {q : Letters A} {S T : Finset Site}

theorem Reads.projective {σ I : Type*} {l : Filter σ} [l.NeBot]
    {r : σ → I → Letters A} {L : (ι →₀ ℕ) → σ → (I → ℝ) →ₗ[ℝ] ℝ}
    (h : Reads l r L p) : Projective p := by
  intro S T he x
  ext d
  rw [map_sum]
  refine tendsto_nhds_unique (tendsto_finsetSum _ (fun y _ => h ⟨T,y⟩ d)) ?_
  refine (h ⟨S,x⟩ d).congr fun s => ?_
  rw [← map_sum]
  congr 1
  funext i
  rw [Finset.sum_apply]
  exact (fiber (r s i).toMeasure he x).symm

variable [Nonempty A]

theorem atom_ne_zero (hq : K.push q = q) (x : Pattern A) : q.toMeasure (event x.1 x.2) ≠ 0 := by
  obtain ⟨κ,hκ,hk⟩ := K.positive
  have hl := K.lower q hκ.le hk
  rw [hq] at hl
  have hp : 0 < (q.toMeasure (event x.1 x.2)).toReal :=
    (pow_pos hκ _).trans_le (hl.entries _ _)
  exact fun hz => hp.ne' (by rw [hz,ENNReal.toReal_zero])

def posterior (hq : K.push q = q) (x : Pattern A) : Letters A :=
  ⟨ProbabilityTheory.cond q.toMeasure (event x.1 x.2),cond_isProbabilityMeasure (atom_ne_zero hq x)⟩

theorem posterior_read (hq : K.push q = q) (h : S ⊆ T) (x : ↥S → A) (y : ↥T → A) :
    frequency (posterior hq ⟨T,y⟩) ⟨S,x⟩ = if project h y = x then 1 else 0 := by
  change (ProbabilityTheory.cond q.toMeasure (event T y) (event S x)).toReal = _
  have he (z : Site → A) (hz : z ∈ event T y) :
      S.restrict (π := fun _ : Site => A) z = project h y :=
    congrArg (project h) (show T.restrict (π := fun _ : Site => A) z = y from hz)
  rw [cond_apply (measurable_event T y)]
  by_cases hx : project h y = x
  · have hsub : event T y ⊆ event S x := fun z hz => (he z hz).trans hx
    rw [ite_eq_left hx,Set.inter_eq_left.mpr hsub,
      ENNReal.inv_mul_cancel (atom_ne_zero hq ⟨T,y⟩) (measure_ne_top _ _),ENNReal.toReal_one]
  have hd : Disjoint (event T y) (event S x) :=
    Set.disjoint_left.mpr fun z hz hz' => hx ((he z hz).symm.trans hz')
  rw [ite_eq_right hx,Set.disjoint_iff_inter_eq_empty.mp hd,measure_empty,mul_zero,
    ENNReal.toReal_zero]

theorem Projective.exact (hp : Projective p) (hq : K.push q = q)
    (h : S ⊆ T) (x : ↥S → A) (d : ι →₀ ℕ) :
    weights p d T (fun i => frequency (posterior hq i) ⟨S,x⟩) = coeff d (p ⟨S,x⟩) := by
  rw [weights_apply,← hp h x,map_sum,Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => by rw [posterior_read hq h x y,mul_ite,mul_one,mul_zero]

theorem Projective.reads (hp : Projective p) (hq : K.push q = q) :
    Reads atTop (fun _ => posterior hq) (weights p) p := by
  rintro ⟨S,x⟩ d
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop S).mono fun _ h => (hp.exact hq h x d).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
