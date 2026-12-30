module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Channel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose common prediction horizons using only the input scale.
Calibration and the causal expansion then supply the finite readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open NonGaussian Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (row Kernel Bounds response factor Absolute weight_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming weight → detectorWeight
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming panel → stationaryPanel
open Gain.Interior (Interval)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

universe u

def difference {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : ℕ → Letters A) (f g : ℕ → ∀ r, Word A r → ℝ) (i : ℕ) :=
  Relative.variation (p i) (q i) (f i) (g i)

private theorem select_width {N : ℕ} {u v : ℝ}
    {P : ℕ → ∀ s : ℕ, N ≤ s → Prop}
    (h : ∃ t : ℕ, u ≤ (t:ℝ) ∧ (t:ℝ) ≤ v ∧
      ∃ s : ℕ, ∃ hs : N ≤ s, t+2*N+4 ≤ s ∧ P t s hs) :
    ∃ t : ℕ, u ≤ (t:ℝ) ∧ (t:ℝ) ≤ v ∧
      ∃ z : {s : ℕ // N ≤ s}, t+2*N+4 ≤ z.val ∧ P t z.val z.property := by
  obtain ⟨t,ht,h₁,s,hs,h₂,h₃⟩ := h
  exact ⟨t,ht,h₁,⟨s,hs⟩,h₂,h₃⟩

def Testable (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L : ℕ) (C₀ : ℝ) : Prop :=
  ∀ {A I σ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter σ} {K : σ → ℕ} {p q : σ → ℕ → Letters A}
    {f g : σ → ℕ → ∀ r, Word A r → ℝ} {x : σ → ℤ → X} {y B : σ → ℝ}
    {H : ∀ s, History I (q s)} {h : ∀ s j S z, 0 < entries (q s j) S z}
    {hh : ∀ s j, Homogeneous (q s j)}
    {k m N L' a₀ J a : ℕ} {d D D₁ P κ r c ε : ℝ} {U : Channel (width m) A}
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ)
    (E : Detector A X) (hN : E.sites ⊆ box N),
    (0:Site) ∉ U.cell → 0 < m → ε ≤ η → 2 ≤ k → 2*k ≤ J →
    0 < d → 0 < D → 0 < D₁ → r ∈ Set.Ioo (0:ℝ) 1 → 0 ≤ c → c ≤ -log r →
    PositiveScale F y → Tendsto K F atTop → (∀ᶠ s in F, 2*C₀*(1-log (y s)) ≤ K s) →
    (∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (c*((K s:ℝ)/2))) →
    (∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D₁ r (y s)) →
    (∀ᶠ s in F, (H s).Related (hh s) (difference (p s) (q s) (f s) (g s)) k (3*K s+1)
      d P (B s)) →
    (∀ᶠ s in F, P ≤ y s^(-(a₀:ℝ)) ∧ B s ≤ y s^(-(a₀:ℝ)) ∧
      ∀ j ≤ 2*K s, (H s).expense D₁ r (y s) j ≤ y s^(-(a₀:ℝ))) →
    (∀ᶠ s in F, Relative.Budget k d D (3*K s+1) (p s) (f s) ∧
      Relative.Budget k d D (3*K s+1) (q s) (g s)) →
    (∀ t : ℤ, ∀ᶠ s in F, x s t = E.read (p s (offset K t s)) - E.read (q s (offset K t s)) ∧
      ∀ T : ℕ, (T:ℝ) ≤ C₀*(1-log (y s)) →
        Interval ν hc κ ε (max L L') T (2*J) a (y s)
          (fun i => p s (offset K t s+i)) (fun i => q s (offset K t s+i))) →
    ∃ T S : σ → ℕ, ∃ hs : ∀ s, N ≤ S s, Readout F ν hc hκ hq E hN hs H K T ε L' x y

theorem prepare {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L : ℕ, ∃ C₀ > (0:ℝ), Testable.{u} ν η L C₀ := by
  obtain ⟨η,hη,L,C₀,hC₀,hc₀⟩ := Feedback.channel_response.{u} hν
  refine ⟨η,hη,L,C₀,hC₀,?_⟩
  intro A I σ _ _ _ _ _ X _ _ F K p q f g x y B H h hh k m N L' a₀ J a d D D₁ P κ r c ε U
    hc hκ hq E hN ho hm hε hk hJ hd hD hD₁ hr hg hg' hy hK hroom hsh he ha hcap hbudget hwin
  have hm₁ := margin_pos hD₁ hr.2
  obtain ⟨C,hC,δ,hδ,hrp⟩ := hc₀ κ hκ m k hk d hd D hD a₀ J a N hJ (2*margin D₁ r) (by positivity)
  have : Nonempty {s : ℕ // N ≤ s} := ⟨⟨N,le_rfl⟩⟩
  choose! T ht₀ ht₁ Z hz hw using fun s hp hs => select_width (hrp (y s) hp hs)
  have hyt := hy.pos.and (hy.zero.eventually_le_const hδ)
  have ht : ∀ᶠ s in F, 2*T s ≤ K s := by
    filter_upwards [hyt,hroom] with s hs h₀
    have : (2:ℝ)*(T s:ℝ) ≤ K s := by linarith only [ht₁ s hs.1 hs.2,h₀]
    exact_mod_cast this
  refine ⟨T,fun s => (Z s).val,fun s => (Z s).property,?_,?_,?_,?_⟩
  · exact (tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono' F
      (hyt.mono fun s hs => ht₀ s hs.1 hs.2) hy.window_top)
  · exact (ht.and hyt).mono fun s hs => ⟨hs.1,hz s hs.2.1 hs.2.2⟩
  · intro t
    filter_upwards [hyt,hwin t] with s hs h₀
    exact ⟨_,_,_,_,Feedback.interval_lower (h₀.2 _ (ht₁ s hs.1 hs.2)) (le_max_right _ _)⟩
  intro t b hb
  refine IsBigO.of_bound (C*detectorWeight E hN) ?_
  filter_upwards [hyt,hwin t,(offset_room hK ht t).2,hsh,he,ha,hcap,hbudget,hb]
    with s hs hu hj hsh he ha hcap hbudget hb
  let j := offset K t s
  obtain ⟨hT,hj₁,_,hj₂,_⟩ := hj
  obtain ⟨hf,hg₁⟩ := hbudget
  have hp : Relative.Budget k d D (T s) (fun i => p s (j+i)) (fun i => f s (j+i)) :=
    ⟨fun i => hf.homogeneous _,fun i hi => hf.calibrated _ (by unfold j; omega)⟩
  have hq₁ : Relative.Budget k d D (T s) (fun i => q s (j+i)) (fun i => g s (j+i)) :=
    ⟨fun i => hg₁.homogeneous _,fun i hi => hg₁.calibrated _ (by unfold j; omega)⟩
  have hi := Feedback.interval_lower (hu.2 _ (ht₁ s hs.1 hs.2)) (le_max_left _ _)
  have h₁ := hw s hs.1 hs.2 (X := X) hc hκ (hq s) hi ho hm hε hT hp hq₁ (H s) (b s) hb (hh s)
  rw [hu.1,Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _),mul_right_comm C]
  refine h₁ ?_ E hN
  intro i hi
  have hij : j+i ≤ 2*K s := by unfold j; omega
  exact he.modulo ha (by omega) hd hD₁ hr (show j+i ≤ 3*K s+1 by omega) hcap.1 hcap.2.1
    (hcap.2.2 _ hij) (charge_right hD₁ hr hs.1 hg' hg hsh _ (by unfold j; omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
