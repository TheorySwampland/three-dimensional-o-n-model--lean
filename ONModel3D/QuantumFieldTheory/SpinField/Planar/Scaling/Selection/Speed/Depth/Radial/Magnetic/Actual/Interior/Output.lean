module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Allowance
import Mathlib.Tactic.Positivity

/-! Construct the signed history on the actual measurement chain
and apply the coupled interior estimate to it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian Filter Asymptotics
open Meet (PositiveScale depth)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History Readout offset offset_zero offset_room
  margin margin_pos growing charge_right shield depth_room Trends)

universe u
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Resolved local_representatives)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Inputs Produces Clips Spans Builds)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Allowance)
open Feedback (summed)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {m N : ℕ} {U : Channel (width m) A} {v : Letters A} {E : Detector A X}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v}
    {σ : Type} {F : Filter σ} [F.NeBot] {K S : σ → ℕ} {q : σ → ℕ → Letters A}
    {V : σ → ℕ → ∀ r, Word A r → ℝ} {G : ∀ s, ℕ → Reverse.Row A (S s)} {y B : σ → ℝ}
    {H : ∀ s, History I (q s)} {h : ∀ s j S z, 0 < entries (q s j) S z}
    {hh : ∀ s j, Homogeneous (q s j)} {hN : E.sites ⊆ box N}
    {hfix : U.push v = v} {hh₀ : Homogeneous v} {h₀ : ∀ S z, 0 < entries v S z}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {k L L' a₀ a R W : ℕ} {d D P κ r c ε η η' C γ ω T : ℝ}
    {L₂ W₂ : ℕ} {η₂ ω₂ γ₀ : ℝ}
variable {β : Group3 →* Equiv.Perm A} {q₀ : ℕ → Letters A} {l : Filter ℕ}
    {a' : σ → ℕ} {N₀ u₀ : ℕ} {γ₁ ρ₀ d' b D₀ S₀ C₀ : ℝ}

theorem output (hh : ∀ s j, Homogeneous (q s j)) (test : Ready.{u} ν η L k W) (bounds : Sensor.Bounds ν η' L' k m ω d C)
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ) (hv : Lower v κ)
    (hs : ∀ s, N ≤ S s)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ min (min η η') η₂) (hk : 2 ≤ k)
    (hd : 0 < d) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 < T)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc' : c ≤ -log r) (hγ : 0 < γ) (hγ' : γ < min ω c)
    (hy : PositiveScale F y) (hK : K = depth y R) (hR : 8 ≤ γ/2*R) (hR' : 2*(W+1) ≤ R)
    (hsize : ∀ᶠ s in F, exp (K s) ≤ 1+(S s:ℝ))
    (prod : Produces I β l q₀ hfix hh₀ h₀ hN k N₀ r ρ₀ d D d' b S₀ C₀ γ₁)
    (hg₁ : γ ≤ γ₁) (hC₀ : 0 < C₀) (hal : Allowance I R m u₀ a₀ D r γ)
    (hclip : ∀ᶠ s in F, Clips m N₀ (3*K s+1) S₀ D₀ ρ₀ (y s))
    (hspan : Spans l F a' K) (heq : ∀ s, q s = fun i => q₀ (a' s+(i+1)))
    (hz : ∀ᶠ s in F, Inputs β U (q s) (V s) k N₀ (3*K s+1) d' b D₀ (y s^(-(u₀:ℝ))) (y s))
    (hV : ∀ᶠ s in F, ∀ j ≤ 3*K s+1, Decays (q s j) (2*k) d P (V s j))
    (hG : ∀ᶠ s in F, ∀ j ≤ 2*K s, Reverse.Cost (q s j) k a (y s)⁻¹ (G s j))
    (hdef : ∀ᶠ s in F, ∀ j < 2*K s, Reverse.Cost (q s j) k a (T*y s^((3:ℝ)/2))
      (defect hc hκ (hq s) (G s) (V s) j))
    (hwin : Windows F ν hc q κ ε (max (max L L') L₂) K)
    (hx : ∀ᶠ s in F, ‖center E hN (hs s) (G s (K s))‖ ≤ 1)
    (hp : Price ν η₂ L₂ k ω₂ γ₀) (hω₂ : 0 < ω₂) (ha : 4 ≤ a) (hg : γ ≤ γ₀)
    (hW₂ : 8 ≤ 2*ω₂*W₂) (hR₂ : 2*(W₂+1) ≤ R) :
    ∃ Z > (0:ℝ), ∀ᶠ s in F, ∀ j : ℕ, 2*j ≤ 3*K s →
      let B := Z*exp (γ*((j:ℤ)-K s).natAbs)*(‖center E hN (hs s) (G s (K s))‖+y s^((3:ℝ)/2))
      Reverse.Cost (q s j) (2*k) (a+1) B (G s j) ∧
      ∃ w : ∀ r, Word A r → ℝ, Decays (q s j) (2*k) d B w ∧
        Couple.Shifts (hh s j) (2*k) d (y s^(-(a₀:ℝ)))
          (summed (q s j) (V s j) - summed (q s j) w) := by
  subst K
  have hK := growing hy (show 0 < R by omega)
  obtain ⟨hpay,hcoeff,hcost⟩ := hal hy
  obtain ⟨H,M₀,L₀,he,hb,hu,hres⟩ := prod (a := a') (K := depth y R) (p := q) (V := V)
    (y := y) (B := fun s => y s^(-(u₀:ℝ))) (P := fun s => y s^(-(a₀:ℝ)))
    (fun s j => positive (hq s j) hκ) hh hγ hg₁ hK hspan heq hz hV (by
      filter_upwards [hy.pos,hclip,hpay C₀ hC₀.le] with s hy hclip hpay
      exact ⟨hy,Real.rpow_nonneg hy.le _,hclip,hpay⟩)
  have hcap : ∀ᶠ s in F, P ≤ y s^(-(a₀:ℝ)) ∧ y s^(-(a₀:ℝ)) ≤ y s^(-(a₀:ℝ)) ∧
      ∀ j ≤ 2*depth y R s, (H s).expense D r (y s) j ≤ y s^(-(a₀:ℝ)) := by
    filter_upwards [hcost P hP.le,he] with s ht he
    exact ⟨ht.1,le_rfl,ht.2 he⟩
  obtain ⟨Z,hZ,hout⟩ := solve test bounds hc hκ hq hv hs ho hm hε hk hd hD hC hP hT hr hc' hγ hγ'
    hy rfl hR hR' hsize hu hres he hb hcap hcoeff hG hdef hwin hx hp hω₂ ha hg hW₂ hR₂
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hout,hb] with s ho hb j hj B
  obtain ⟨⟨w,hw,heq⟩,hc⟩ := ho j hj
  refine ⟨hc,w,hw,?_⟩
  rw [heq]
  exact hb.shifts j (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
