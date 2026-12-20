module

public import ONModel3D.StatisticalMechanics.Directional.Influence
public import ONModel3D.StatisticalMechanics.Directional.Agreement
public import ONModel3D.StatisticalMechanics.Directional.Prior

/-! The conditional spin expectation after observing all the labels in U,
with arbitrary exterior edge values. The extension is retained only to
evaluate tests on the full configuration. See ising-ii/random.md, lines 95–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}

def likelihood (U : Finset Site) (z : M.Record) (σ : SpinConfiguration N) :=
  ∏ i ∈ U, M.prob (σ i) (z i)

def factor (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :=
  Real.exp (β * energy U b σ) * M.likelihood U z σ

def normal (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :=
  prior U σ (M.factor U z b)

def mean (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (F : SpinConfiguration N → ℝ) :=
  prior U σ (fun τ => M.factor U z b τ * F τ) / M.normal U z b σ

theorem likelihood_pos (U : Finset Site) (z : M.Record) (σ : SpinConfiguration N) :
    0 < M.likelihood U z σ := Finset.prod_pos fun _ _ => M.prob_pos _ _

theorem likelihood_continuous (U : Finset Site) (z : M.Record) :
    Continuous (M.likelihood U z) :=
  continuous_finsetProd _ fun i _ => (M.continuous_prob (z i)).comp (continuous_apply i)

theorem factor_pos (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :
    0 < M.factor U z b σ := mul_pos (Real.exp_pos _) (M.likelihood_pos U z σ)

theorem factor_joint (U : Finset Site) (z : M.Record) :
    Continuous (Function.uncurry (M.factor U z)) :=
  (continuous_const.mul (continuous_energy U)).rexp.mul
    ((M.likelihood_continuous U z).comp continuous_snd)

theorem factor_continuous (U : Finset Site) (z : M.Record) (b : Boundary N) :
    Continuous (M.factor U z b) :=
  Continuous.uncurry_left b (M.factor_joint U z)

theorem normal_pos (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :
    0 < M.normal U z b σ := prior_pos U σ (M.factor_continuous U z b) (M.factor_pos U z b)

theorem factor_depends (U : Finset Site) (z : M.Record) (b : Boundary N) :
    DependsOn (M.factor U z b) (U : Set Site) := by
  intro σ τ h
  rw [factor,factor,energy_depends U b h]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => by rw [h i hi])

theorem factor_agree (z : M.Record) (h : Agrees U b b') :
    M.factor U z b = M.factor U z b' :=
  funext fun σ => by rw [factor,factor,h.energy_eq]

theorem normal_agree (z : M.Record) (h : Agrees U b b') (σ : SpinConfiguration N) :
    M.normal U z b σ = M.normal U z b' σ := by rw [normal,normal,M.factor_agree z h]

theorem mean_agree (z : M.Record) (h : Agrees U b b') (σ : SpinConfiguration N)
    (F : SpinConfiguration N → ℝ) :
    M.mean U z b σ F = M.mean U z b' σ F := by rw [mean,mean,M.factor_agree z h,M.normal_agree z h]

theorem normal_eq (U : Finset Site) (z : M.Record) (b : Boundary N) (σ τ : SpinConfiguration N) :
    M.normal U z b σ = M.normal U z b τ :=
  prior_eq U σ τ (M.factor_depends U z b)

theorem mean_eq (U : Finset Site) (z : M.Record) (b : Boundary N)
    (h : ∀ η : Pattern N U, F (fillRegion U σ η) = F (fillRegion U τ η)) :
    M.mean U z b σ F = M.mean U z b τ F := by
  rw [mean, mean, M.normal_eq U z b σ τ]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun η => ?_))
  dsimp only
  rw [h]
  exact congrArg (· * _) (M.factor_depends U z b fun i hi => by
    simp only [fillRegion,dite_eq_left (show i ∈ U from hi)])

theorem mean_range (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (hf : Continuous F) (hr : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    M.mean U z b σ F ∈ Set.Icc (0:ℝ) 1 := by
  have hp := M.normal_pos U z b σ
  have hn : ∀ x, 0 ≤ M.factor U z b x * F x :=
    fun x => mul_nonneg (M.factor_pos U z b x).le (hr x).1
  constructor
  · exact div_nonneg (integral_nonneg (fun _ => hn _)) hp.le
  · apply (div_le_one hp).mpr
    have hi {f : SpinConfiguration N → ℝ} (hc : Continuous f) :
        Integrable (fun η => f (fillRegion U σ η)) (reference N U) :=
      (hc.comp (continuous_fill _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hw := M.factor_continuous U z b
    exact integral_mono (hi (hw.mul hf)) (hi hw)
      (fun _ => mul_le_of_le_one_right (M.factor_pos U z b _).le (hr _).2)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
