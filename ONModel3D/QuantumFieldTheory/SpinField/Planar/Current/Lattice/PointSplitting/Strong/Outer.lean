module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Mixed

/-!
# The target density and the two parts of the pair

The density of the current with a moving polarization has a fixed local
majorant. The pair is cut at a multiple of its length. Its outer part is
dominated and its inner part vanishes in the mean.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Lattice.Contact (BondBound Dominated Subcritical exponent subcritical_exponent limit_dominated
  limit_measurable vanishing_atBot weight_nonneg)
open Insertion (closeSet)
open Set
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C β γ : ℝ} {G : Mixed} {n : ℕ}
  {a : ℕ → Spacing} {ξ : ℕ → Site}

theorem density_sum (hc : ScalarCurrentKernel.IsConserved G) (l : Fin n → Fin 2) (v : Point 2)
    {x : Config 2 (n + 1)} (hx : Function.Injective x) :
    density G l v x = ∑ i, v i * G (n + 1) (Contact.slots i l) x :=
  flow_sum hc (Current.spin ∘ l) hx v

theorem density_measurable (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hc : ScalarCurrentKernel.IsConserved G) (ha : Vanishing a) (l : Fin n → Fin 2)
    (v : Point 2) : AEStronglyMeasurable (density G l v) := by
  have hm : AEStronglyMeasurable fun x : Config 2 (n + 1) =>
      ∑ i, v i * G (n + 1) (Contact.slots i l) x :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (limit_measurable hs ha _).const_mul (v i)
  exact hm.congr ((ConstructiveQFT.Model.Ising3D.ScalingLimit.ae_injective_config (n + 1)).mono
    fun x hx => (density_sum hc l v hx).symm)

theorem density_dominated (hb : BondBound ν z γ) (hγ : 0 ≤ γ)
    (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hc : ScalarCurrentKernel.IsConserved G) (ha : Vanishing a) (l : Fin n → Fin 2)
    {v : ℕ → Point 2} (hv : ∀ k i, |v k i| ≤ 1) :
    Dominated (exponent γ n) fun k => density G l (v k) := by
  intro R
  choose D hD using fun i => limit_dominated hb hγ hs ha i l R
  refine ⟨∑ i, D i, .of_forall fun k x hx hi => ?_⟩
  change |density G l (v k) x| ≤ _
  rw [density_sum hc l (v k) hi, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨_, hd⟩ := (hD i).exists
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv k i)).trans (hd x hx hi)

/-- The lattice density of the moving pair, constant on cells. -/
def cell (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (ξ : ℕ → Site) (l : Fin n → Fin 2) (k : ℕ) (x : Config 2 (n + 1)) : ℝ :=
  latticeCorrelation ν (observable ν z k) (a k) (slots ξ l) (place (a k) k ξ l x)

theorem cell_measurable (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (ξ : ℕ → Site) (l : Fin n → Fin 2) (k : ℕ) :
    Measurable (cell ν z a ξ l k) := by
  refine (measurable_of_countable
    (latticeCorrelation ν (observable ν z k) (a k) (slots ξ l))).comp ?_
  refine Measurable.of_eval fun j => Measurable.of_eval fun m => ?_
  unfold place site
  simp only [round_eq]
  have hj : Measurable fun x : Config 2 (n + 1) => x j := measurable_pi_apply j
  have hx : Measurable fun x : Config 2 (n + 1) => x j m := (measurable_pi_apply m).comp hj
  exact Int.measurable_floor.comp (((hx.div_const _).sub_const _).add_const _)

theorem length_zero (ha : Vanishing a) (hf : (Probe.pair ξ).Fits a) :
    Tendsto (fun k => length (a k) (ξ k)) atTop (𝓝 0) :=
  wide_zero (l := .inr (.pair ξ)) ha fun c hc => by
    cases Sum.inr.inj hc
    exact hf

/-- The configurations with a spin within 640 lengths of the pair. -/
def nearby (n : ℕ) (a : ℕ → Spacing) (ξ : ℕ → Site) (k : ℕ) : Set (Config 2 (n + 1)) :=
  nearSet n 640 (length (a k) (ξ k))

theorem outer_dominated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hB : SpinPairMeasurement ν K Δ C B G) (hr : Replaces ν) (hγ : Δ < γ) (hγ' : γ < 3 / 2)
    (ha : Vanishing a) (hf : (Probe.pair ξ).Fits a) (l : Fin n → Fin 2) :
    Dominated (exponent γ n) fun k => (nearby n a ξ k)ᶜ.indicator (cell ν z a ξ l k) := by
  obtain ⟨E, hE, N, hN⟩ := far_bound hν hS h ht hB hr hγ hγ' n
  intro R
  refine ⟨E, ?_⟩
  have hl := (length_zero ha hf).const_mul 640
  rw [mul_zero] at hl
  filter_upwards [(vanishing_atBot ha).eventually hN, (reach_atTop hf.1).eventually_ge_atTop N,
    hl.eventually_le_const one_pos] with k hk h₁ h₂ x _ hi
  by_cases hx : x ∈ (nearby n a ξ k)ᶜ
  · rw [indicator_of_mem hx]
    exact hk k ξ h₁ h₂ l x hi hx
  · rw [indicator_of_notMem hx, abs_zero]
    exact mul_nonneg hE.le (weight_nonneg _ _)

theorem outer_pointwise (hm : HasMixedLimit ν z G) (ha : Vanishing a)
    (hf : (Probe.pair ξ).Fits a) (l : Fin n → Fin 2) {x : Config 2 (n + 1)}
    (hx : Function.Injective x) :
    Tendsto (fun k => (nearby n a ξ k)ᶜ.indicator (cell ν z a ξ l k) x -
      density G l ((Probe.pair ξ).polarization k) x) atTop (𝓝 0) := by
  have hslot : ∀ i c, slots ξ l i = .inr c → c.Fits a := by
    refine Fin.cases (fun c hc => ?_) fun i c hc => ?_
    · cases Sum.inr.inj hc
      exact hf
    · exact (Sum.inl_ne_inr hc).elim
  have hu := (hm a ha (n + 1) (slots ξ l) hslot [] {x} isCompact_singleton
    (by rintro _ rfl; exact hx)).tendsto_at (mem_singleton x)
  have hl (k : ℕ) : label k ∘ slots ξ l =
      Fin.cons (.inr ((), (Probe.pair ξ).polarization k)) (Current.spin ∘ l) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    rfl
  have hd : ∀ᶠ k in atTop, x ∈ (nearby n a ξ k)ᶜ := by
    have hj (j : Fin n) : ∀ᶠ k in atTop, 640 * length (a k) (ξ k) < radius (Fin.tail x j - x 0) := by
      have h₀ := (length_zero ha hf).const_mul 640
      rw [mul_zero] at h₀
      exact h₀.eventually_lt_const (Stress.Geometry.radius_pos
        (sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero j))))
    filter_upwards [eventually_all.mpr hj] with k hk
    rintro ⟨j, hn⟩
    exact lt_asymm hn (hk j)
  refine hu.congr' ?_
  filter_upwards [hd] with k hk
  rw [indicator_of_mem hk, hl]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end
