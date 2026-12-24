module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Place
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel

/-! At zero magnetization the translation averages of the laws with a small
placed energy converge to the isotropic state on fine quotients. The convergence
is uniform in the number and the positions of the placed functions. Every
limit is a stationary Gibbs state, and there is only one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter MeasureTheory PhaseDiagram
open scoped Topology
open FixedCenter.Large.Angle (cube)

variable {N : ℕ+} {β : ℝ}

/-- A quotient whose kernel has large period embeds a given region. -/
theorem exists_injOn (S : Finset Site) : ∃ q : ℕ, 0 < q ∧ ∀ (T : Type) [AddCommGroup T]
    (p : Site →+ T), (∀ x, p x = 0 → ∀ k, (q : ℤ) ∣ x k) → Set.InjOn p (S : Set Site) := by
  classical
  let D := (S ×ˢ S).sup fun z => ∑ k, (z.1 k - z.2 k).natAbs
  refine ⟨D + 1, D.succ_pos, fun T _ p hq x hx y hy he => ?_⟩
  have h0 : p (x - y) = 0 := by rw [map_sub, he, sub_self]
  funext k
  have h2 : (x k - y k).natAbs ≤ D :=
    (Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Finset.le_sup
        (f := fun z : Site × Site => ∑ k, (z.1 k - z.2 k).natAbs)
        (Finset.mem_product.mpr ⟨hx, hy⟩ : (x, y) ∈ S ×ˢ S))
  refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (hq _ h0 k) ?_)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_succ_of_le h2

/-- A limit of states with vanishing defects is a Gibbs state. -/
theorem gibbs_of_defect {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hu : Tendsto u l (𝓝 ν))
    (hd : ∀ (Λ S : Finset Site) (F : C(Pattern N S, ℝ)),
      Tendsto (fun i => ∫ σ, defect β Λ F σ ∂(u i).toMeasure) l (𝓝 0)) : IsGibbsState β ν := by
  rw [isGibbsState_iff]
  intro Λ S F
  have h := tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_integral_continuousMap (defect β Λ F)).tendsto ν).comp hu)
    (hd Λ S F)
  exact sub_eq_zero.mp ((ExternalField.integral_sub_continuous ν (observe F).continuous
    (continuous_resample β Λ (observe F))).symm.trans h)

variable {m : ℕ} {Θ ι : Type} {Y : Θ → C(↥(cube m) → Spin N, ℝ)} {A : ℝ}

theorem tendsto_orbitState (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hA : ∀ θ ω, |Y θ ω| ≤ A) {T : ℕ → Type} [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)]
    {p : ∀ n, Site →+ T n} (hp : ∀ S : Finset Site, ∀ᶠ n in atTop, Set.InjOn (p n) (S : Set Site))
    {s : ℕ → ℝ} (h0 : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 0)) (P : ∀ n, Finset (T n))
    (τ : ∀ n, T n → Θ) :
    Tendsto (fun n => orbitState (p n) (loadLaw β (p n) (load Y (p n) (P n) (τ n) (s n)))) atTop
      (𝓝 (isotropicState N β)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun n => orbitState (p n) (loadLaw β (p n) (load Y (p n) (P n) (τ n) (s n)))
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  have ht : IsTranslationInvariant (U.map u).lim := (isClosed_translationInvariant N).mem_of_tendsto
    hu (Eventually.of_forall fun n => stationary_orbitState _ _)
  have hg : IsGibbsState β (U.map u).lim := by
    refine gibbs_of_defect hu fun Λ S F => Tendsto.mono_left ?_ hU
    have hb : Tendsto (fun n => 2 * ‖observe F‖ *
        (Real.exp (s n * (((m^3 * Λ.card : ℕ) : ℝ) * A)) - 1)) atTop (𝓝 0) := by
      have h := (((hs.mul_const (((m^3 * Λ.card : ℕ) : ℝ) * A)).rexp).sub_const 1).const_mul
        (2 * ‖observe F‖)
      simpa using h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hp (neighborhood Λ ∪ S)] with n hn
    exact abs_integral_defect_orbit_le hn F hA (h0 n) (P n) (τ n)
  rw [← stationary_eq_isotropic_of_zero hβ hz ht hg]
  exact hu

/-- The averaged laws are close to the isotropic state on finitely many tests. -/
theorem exists_orbit_near [Finite ι] (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hA : ∀ θ ω, |Y θ ω| ≤ A) (G : ι → C(SpinConfiguration N, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ q : ℕ, 0 < q ∧ ∀ (T : Type) [AddCommGroup T] [Fintype T] (p : Site →+ T),
      (∀ x, p x = 0 → ∀ k, (q : ℤ) ∣ x k) → ∀ s, 0 ≤ s → s ≤ s₀ → ∀ (P : Finset T) (τ : T → Θ) (i : ι),
        |(∫ σ, G i σ ∂(orbitState p (loadLaw β p (load Y p P τ s))).toMeasure) -
          ∫ σ, G i σ ∂(isotropicState N β).toMeasure| ≤ ε := by
  by_contra hc
  push Not at hc
  choose T g f p hd s h0 h1 P τ i hi using fun n : ℕ =>
    hc (1 / ((n:ℝ) + 1)) (by positivity) (n + 1).factorial (n + 1).factorial_pos
  have hp (S : Finset Site) : ∀ᶠ n in atTop, Set.InjOn (p n) (S : Set Site) := by
    obtain ⟨q, hq, h⟩ := exists_injOn S
    filter_upwards [eventually_ge_atTop q] with n hn
    refine h (T n) (p n) fun x hx k => ?_
    exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hq (by omega))).trans (hd n x hx k)
  have ht := tendsto_orbitState hβ hz hA hp h0
    (squeeze_zero h0 h1 tendsto_one_div_add_atTop_nhds_zero_nat) P τ
  have he : ∀ᶠ n in atTop, ∀ i, |(∫ σ, G i σ
      ∂(orbitState (p n) (loadLaw β (p n) (load Y (p n) (P n) (τ n) (s n)))).toMeasure) -
        ∫ σ, G i σ ∂(isotropicState N β).toMeasure| < ε := by
    rw [eventually_all]
    intro i
    exact Metric.tendsto_nhds.mp
      (((ProbabilityMeasure.continuous_integral_continuousMap (G i)).tendsto _).comp ht) ε hε
  obtain ⟨n, hn⟩ := he.exists
  exact absurd (hn (i n)) (not_lt.mpr (hi n).le)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
