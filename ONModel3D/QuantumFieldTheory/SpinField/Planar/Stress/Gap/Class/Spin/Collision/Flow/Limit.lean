module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Equation

/-! The rescaled three-point kernel has the same boundary value for
two spectator paths approaching a common nonzero position. Only
analyticity at separated configurations enters the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Tower.Charge (tensorAction)
open scoped Topology

variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {a b : ι} {u z : Point 2} {t : ℝ}

abbrev Parameter := Point 2 × Point 2 × ℝ

def family (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (a b : ι)
    (p : Parameter) :=
  normalized H τ a b p.1 p.2.1 p.2.2

theorem family_continuous (hH : PointSource.Joint ν Y H) {p : Parameter}
    (hp : Ready p.1 p.2.1 p.2.2 t) (ht : 0 < t) :
    ContinuousAt (fun q => family H τ a b q t) p := by
  have hz : Tendsto (fun q : Parameter => q.2.1) (𝓝 p) (𝓝 p.2.1) :=
    continuous_snd.fst.tendsto p
  have hr : Tendsto (fun q : Parameter => q.2.2) (𝓝 p) (𝓝 p.2.2) :=
    continuous_snd.snd.tendsto p
  have hu := hp.path_limit (continuous_fst.tendsto p) hz hr (tendsto_const_nhds (x := t))
  have he : Tendsto (fun q : Parameter => (![path q.1 q.2.1 q.2.2 t,0,q.2.1] : Config 2 3))
      (𝓝 p) (𝓝 (![path p.1 p.2.1 p.2.2 t,0,p.2.1] : Config 2 3)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact hu
    · exact tendsto_const_nhds
    · exact hz
  refine tendsto_pi_nhds.mpr fun s => ?_
  exact ((hH.analytic ![τ s,a,b] (hp.injective ht)).continuousAt.tendsto.comp he).const_mul (t^3)

def Stationary (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (a b : ι) : Prop :=
  ∀ p w : Point 2, w ≠ 0 → Function.Injective (![p,0,w] : Config 2 3) →
    ∀ s, tensorAction H τ ![τ s,a,b] ![p,0,w] (field w) 0 (Insertion.pair s) = 0

theorem near_equation (hH : PointSource.Joint ν Y H) (he : Stationary H τ a b)
    (hu : u ≠ 0) (hz : z ≠ 0) :
    ∀ᶠ p : Parameter × ℝ in 𝓝 ((u,z,0),0), 0 < p.2 →
      ContinuousAt (fun y => family H τ a b y p.2) p.1 ∧
      DifferentiableAt ℝ (family H τ a b p.1) p.2 ∧
      ‖deriv (family H τ a b p.1) p.2‖ ≤
        (size (inversion z) u + 1) * ‖family H τ a b p.1 p.2‖ := by
  let p₀ : Parameter × ℝ := ((u,z,0),0)
  have h := eventually_ready hu hz (continuous_fst.fst.tendsto p₀)
    (continuous_fst.snd.fst.tendsto p₀) (continuous_fst.snd.snd.tendsto p₀)
    (continuous_snd.tendsto p₀)
  filter_upwards [h] with p hp ht
  have hi := hp.1.injective ht
  have hd := equation hH hp.1.pole hi (he _ _ hp.1.spectator hi)
  refine ⟨family_continuous hH hp.1 ht,hd.differentiableAt,?_⟩
  unfold family
  rw [hd.deriv,norm_neg]
  exact (effect_bound ..).trans (mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _))

theorem moving {α : Type} {l : Filter α} {U Z Z' : α → Point 2} {R : α → ℝ}
    (hH : PointSource.Joint ν Y H) (he : Stationary H τ a b)
    (hu : u ≠ 0) (hz : z ≠ 0) (hU : Tendsto U l (𝓝 u))
    (hZ : Tendsto Z l (𝓝 z)) (hZ' : Tendsto Z' l (𝓝 z))
    (hR : Tendsto R l (𝓝[>] 0)) :
    Tendsto (fun i => R i ^ 3 • sample H τ a b (R i • U i) (Z i) -
      R i ^ 3 • sample H τ a b (R i • U i) (Z' i)) l (𝓝 0) := by
  have h₀ := (tendsto_nhdsWithin_iff.mp hR).1
  have hc := add_pos_of_nonneg_of_pos (size_nonneg (inversion z) u) zero_lt_one
  have ht := Puncture.common (F := family H τ a b) hc (near_equation hH he hu hz)
    (hU.prodMk_nhds (hZ.prodMk_nhds h₀)) (hU.prodMk_nhds (hZ'.prodMk_nhds h₀)) hR
  simpa only [family,normalized,path_self] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
