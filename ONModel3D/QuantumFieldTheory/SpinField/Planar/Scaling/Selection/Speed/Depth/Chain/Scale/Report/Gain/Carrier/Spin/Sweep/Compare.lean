module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Control
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A convergent causal history with stationary identification
gives both parts of the local comparison at the same input scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open NonGaussian Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed Represented)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (row Kernel Bounds response factor Absolute Separates)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming panel → stationaryPanel
open Gain.Interior (Interval)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

universe u

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {m N : ℕ} {U : Channel (width m) A} {v : Letters A} {E : Detector A X}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v}

structure Resolved (hfix : U.push v = v) (hh : Homogeneous v)
    (h : ∀ S z, 0 < entries v S z) (hN : E.sites ⊆ box N)
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v) (γ : ℝ) : Prop where
  rigid : Rigid M₀ γ
  visible : ∃ J, Visible M₀ (fun l => panelAt J h hh (L₀ l)) (γ/2)
  separates : Absolute hfix hh E hN L₀ → Separates M₀ (stationaryPanel hfix hh E hN L₀)

variable {σ : Type} {F : Filter σ} [F.NeBot] {K : σ → ℕ} {p q : σ → ℕ → Letters A}
    {f g : σ → ℕ → ∀ r, Word A r → ℝ} {x : σ → ℤ → X} {y B : σ → ℝ}
    {H : ∀ s, History I (q s)} {h : ∀ s j S z, 0 < entries (q s j) S z}
    {hh : ∀ s j, Homogeneous (q s j)} {hN : E.sites ⊆ box N}
    {hfix : U.push v = v} {hh₀ : Homogeneous v} {h₀ : ∀ S z, 0 < entries v S z}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {k L L' a₀ J a R : ℕ} {d D D₁ P κ r c ε η η' C C₀ γ ω : ℝ}

theorem compared (test : Testable.{u} ν η L C₀) (bounds : Bounds ν η' L' k m ω d C)
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ) (hv : Lower v κ)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ min η η') (hk : 2 ≤ k) (hJ : 2*k ≤ J)
    (hd : 0 < d) (hD : 0 < D) (hD₁ : 0 < D₁) (hC : 0 < C) (hP : 0 < P)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc' : c ≤ -log r) (hγ : 0 < γ) (hγ' : γ < min ω c)
    (hy : PositiveScale F y) (hK : K = depth y R) (hR : 8 ≤ γ/2*R) (hR' : 2*C₀ ≤ R)
    (hx : ∀ᶠ s in F, ‖x s 0‖ ≤ 1)
    (u : Trends F K H M₀ L₀) (z : Resolved hfix hh₀ h₀ hN M₀ L₀ γ)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D₁ r (y s))
    (b : ∀ᶠ s in F, (H s).Related (hh s) (difference (p s) (q s) (f s) (g s)) k (3*K s+1)
      d P (B s))
    (hcap : ∀ᶠ s in F, P ≤ y s^(-(a₀:ℝ)) ∧ B s ≤ y s^(-(a₀:ℝ)) ∧
      ∀ j ≤ 2*K s, (H s).expense D₁ r (y s) j ≤ y s^(-(a₀:ℝ)))
    (hA : ∀ A ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 2*K s,
      A*exp (γ*((j:ℤ)-K s).natAbs) ≤ y s^(-(a₀:ℝ)))
    (hbudget : ∀ᶠ s in F, Relative.Budget k d D (3*K s+1) (p s) (f s) ∧
      Relative.Budget k d D (3*K s+1) (q s) (g s))
    (hwin : ∀ t : ℤ, ∀ᶠ s in F, x s t = E.read (p s (offset K t s)) - E.read (q s (offset K t s)) ∧
      ∀ T : ℕ, (T:ℝ) ≤ C₀*(1-log (y s)) →
        Interval ν hc κ ε (max L L') T (2*J) a (y s)
          (fun i => p s (offset K t s+i)) (fun i => q s (offset K t s+i))) :
    ∀ n : ℕ, ∀ δ > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ s in F,
      (∀ j t : ℕ, j+t ≤ 2*K s+1 →
        Represented (q := fun i => q s (j+i)) (fun i => hh s (j+i)) k 27 d (y s^(-(a₀:ℝ))) t γ
          (A*exp (γ*((j:ℤ)-K s).natAbs)*(‖x s 0‖+y s^((3:ℝ)/2)))
          (fun i => difference (p s) (q s) (f s) (g s) (j+i))) ∧
      ∀ t : ℤ, t.natAbs ≤ n → ‖x s t-x s 0‖ ≤ δ*‖x s 0‖+A*y s^((3:ℝ)/2) := by
  have hγc := hγ'.trans_le (min_le_right _ _)
  have hsh : ∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (γ/2*((K s:ℝ)/2)) := by
    rw [hK]
    simpa only [one_mul] using shield hy (half_pos hγ).le hR 1
  have hroom : ∀ᶠ s in F, 2*C₀*(1-log (y s)) ≤ K s := by
    rw [hK]
    exact depth_room hy hR'
  obtain ⟨T,S,hs,w⟩ := test (a₀ := a₀) hc hκ hq E hN ho hm (hε.trans (min_le_left _ _)) hk hJ
    hd hD hD₁ hr (half_pos hγ).le ((half_lt_self hγ).le.trans (hγc.le.trans hc')) hy u.growing
    hroom hsh e b hcap hbudget hwin
  obtain ⟨J₀,hJ₀⟩ := z.visible
  obtain ⟨⟨C₁,h₁,hb⟩,hg⟩ := w.control u bounds hC hD₁ hr hc' ho hm (hε.trans (min_le_right _ _))
    hd hk hv hfix hh₀ h₀ J₀ hJ₀ z.rigid hγ hγ' z.separates hy hK hR hP e b
  obtain ⟨C₂,h₂,hrp⟩ := local_representatives (x := fun s => ‖x s 0‖) hy
    (hx.mono fun _ h => ⟨norm_nonneg _,h⟩) hr hc' hγ hγc hd hD₁ (by omega) e b
    (hcap.mono fun _ h => ⟨h.1,h.2.1⟩) hsh hA h₁ hb
  intro n δ hδ
  obtain ⟨C₃,h₃,hg⟩ := hg n δ hδ
  refine ⟨max C₂ C₃,h₂.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hrp,hg,hy.pos] with s h₄ h₅ h₆
  constructor
  · intro j t hj
    refine larger (h₄ j t hj) (by positivity) ?_ le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (by positivity)
  intro t ht
  exact (h₅ t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg h₆.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
