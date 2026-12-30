module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Compare
import Mathlib.Tactic.Positivity

/-! Apply the low recurrence estimate with the signed readout. The
small representative exists on every subinterval around the center. -/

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

theorem control (test : Ready.{u} ν η L k W) (bounds : Sensor.Bounds ν η' L' k m ω d C)
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ) (hv : Lower v κ)
    (hs : ∀ s, N ≤ S s)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ min η η') (hk : 2 ≤ k)
    (hd : 0 < d) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 < T)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc' : c ≤ -log r) (hγ : 0 < γ) (hγ' : γ < min ω c)
    (hy : PositiveScale F y) (hK : K = depth y R) (hR : 8 ≤ γ/2*R) (hR' : 2*(W+1) ≤ R)
    (hsize : ∀ᶠ s in F, exp (K s) ≤ 1+(S s:ℝ))
    (u : Trends F K H M₀ L₀) (z : Resolved hfix hh₀ h₀ hN M₀ L₀ γ)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s))
    (b : ∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d P (B s))
    (hcap : ∀ᶠ s in F, P ≤ y s^(-(a₀:ℝ)) ∧ B s ≤ y s^(-(a₀:ℝ)) ∧
      ∀ j ≤ 2*K s, (H s).expense D r (y s) j ≤ y s^(-(a₀:ℝ)))
    (hA : ∀ A ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 2*K s,
      A*exp (γ*((j:ℤ)-K s).natAbs) ≤ y s^(-(a₀:ℝ)))
    (hG : ∀ᶠ s in F, ∀ j ≤ 2*K s, Reverse.Cost (q s j) k a (y s)⁻¹ (G s j))
    (hdef : ∀ᶠ s in F, ∀ j < 2*K s, Reverse.Cost (q s j) k a (T*y s^((3:ℝ)/2))
      (defect hc hκ (hq s) (G s) (V s) j))
    (hwin : ∀ t : ℤ, ∀ᶠ s in F, ∃ (p : ℕ → Letters A) (b a : ℕ) (δ : ℝ),
      Interval ν hc κ ε (max L L') (depth y W s) b a δ p (fun j => q s (offset K t s+j)))
    (hx : ∀ᶠ s in F, ‖center E hN (hs s) (G s (K s))‖ ≤ 1) :
    ∃ A > (0:ℝ), ∀ᶠ s in F, ∀ j t : ℕ, j+t ≤ 2*K s+1 →
      Feedback.Represented (q := fun i => q s (j+i)) (fun i => hh s (j+i)) k 27 d
        (y s^(-(a₀:ℝ))) t γ
        (A*exp (γ*((j:ℤ)-K s).natAbs)*(‖center E hN (hs s) (G s (K s))‖+y s^((3:ℝ)/2)))
        (fun i => V s (j+i)) := by
  have hγc := hγ'.trans_le (min_le_right _ _)
  have hsh : ∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (γ/2*((K s:ℝ)/2)) := by
    rw [hK]
    simpa only [one_mul] using shield hy (half_pos hγ).le hR 1
  have hroom : ∀ᶠ s in F, 2*depth y W s ≤ K s := by
    rw [hK]
    exact separate hy hR'
  have w := test (a₀ := a₀) hc hκ hq E hN hs ho hm (hε.trans (min_le_left _ _)) hd hD hT hr
    (half_pos hγ).le ((half_lt_self hγ).le.trans (hγc.le.trans hc')) hy u.growing
    (hroom.and hsize) hsh e b hcap hG hdef hwin
  obtain ⟨J₀,hJ₀⟩ := z.visible
  obtain ⟨⟨C₁,h₁,hb⟩,_⟩ := w.control u bounds hC hD hr hc' ho hm (hε.trans (min_le_right _ _))
    hd hk hv hfix hh₀ h₀ J₀ hJ₀ z.rigid hγ hγ' z.separates hy hK hR hP e b
  rw [offset_zero] at hb
  exact local_representatives (x := fun s => ‖center E hN (hs s) (G s (K s))‖) hy
    (hx.mono fun _ h => ⟨norm_nonneg _,h⟩) hr hc' hγ hγc hd hD (by omega) e b
    (hcap.mono fun _ h => ⟨h.1,h.2.1⟩) hsh hA h₁ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
