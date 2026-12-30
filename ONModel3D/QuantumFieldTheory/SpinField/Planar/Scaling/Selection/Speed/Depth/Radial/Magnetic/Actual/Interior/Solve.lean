module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Window
import Mathlib.Tactic.Positivity

/-! Joint interior improvement of a signed law and the forward
potential of its causal history. -/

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
    {L₂ W₂ : ℕ} {η₂ ω₂ γ₀ : ℝ}

theorem solve (test : Ready.{u} ν η L k W) (bounds : Sensor.Bounds ν η' L' k m ω d C)
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ) (hv : Lower v κ)
    (hs : ∀ s, N ≤ S s)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ min (min η η') η₂) (hk : 2 ≤ k)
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
    (hwin : Windows F ν hc q κ ε (max (max L L') L₂) K)
    (hx : ∀ᶠ s in F, ‖center E hN (hs s) (G s (K s))‖ ≤ 1)
    (hp : Price ν η₂ L₂ k ω₂ γ₀) (hω₂ : 0 < ω₂) (ha : 4 ≤ a) (hg : γ ≤ γ₀)
    (hW₂ : 8 ≤ 2*ω₂*W₂) (hR₂ : 2*(W₂+1) ≤ R) :
    ∃ A > (0:ℝ), ∀ᶠ s in F, ∀ j : ℕ, 2*j ≤ 3*K s →
      let B := A*exp (γ*((j:ℤ)-K s).natAbs)*(‖center E hN (hs s) (G s (K s))‖+y s^((3:ℝ)/2))
      Source.Bound (q s j) k d B (Couple.total (H s).M (H s).L (H s).b (H s).W j) ∧
      Reverse.Cost (q s j) (2*k) (a+1) B (G s j) := by
  have hγc := hγ'.trans_le (min_le_right _ _)
  have hsh : ∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (γ/2*((K s:ℝ)/2)) := by
    rw [hK]
    simpa only [one_mul] using shield hy (half_pos hγ).le hR 1
  have hroom : ∀ᶠ s in F, 2*depth y W s ≤ K s := by rw [hK]; exact separate hy hR'
  have hε₁ := hε.trans (min_le_left _ _)
  have hn := (hwin.lower (le_max_left _ _)).near hy u.growing hK hR'
  obtain ⟨Z,hZ,hv'⟩ := control test bounds hc hκ hq hv hs ho hm hε₁ hk hd hD hC hP hT hr hc'
    hγ hγ' hy hK hR hR' hsize u z e b hcap hA hG hdef hn hx
  have h₄ : 4 ≤ R := by
    have : W₂ ≠ 0 := by
      intro hw
      rw [hw,Nat.cast_zero,mul_zero] at hW₂
      norm_num at hW₂
    omega
  let x := fun s => ‖center E hN (hs s) (G s (K s))‖
  obtain ⟨Y,hY,hcost⟩ := improve hp hc hκ hq ho hm (hε.trans (min_le_right _ _)) ha hd hT hω₂
    hγ.le hg hy hK h₄ hW₂ hR₂ hsize (hwin.lower (le_max_right _ _)) hG hdef x
    (.of_forall fun _ => norm_nonneg _) hZ hv'
  have w := test (a₀ := a₀) hc hκ hq E hN hs ho hm (hε₁.trans (min_le_left _ _)) hd hD hT hr
    (half_pos hγ).le ((half_lt_self hγ).le.trans (hγc.le.trans hc')) hy u.growing
    (hroom.and hsize) hsh e b hcap hG hdef hn
  obtain ⟨J₀,hJ₀⟩ := z.visible
  obtain ⟨⟨C₁,h₁,hb⟩,_⟩ := w.control u bounds hC hD hr hc' ho hm (hε₁.trans (min_le_right _ _))
    hd hk hv hfix hh₀ h₀ J₀ hJ₀ z.rigid hγ hγ' z.separates hy hK hR hP e b
  rw [offset_zero] at hb
  let A₀ := Source.gain (Fintype.card I*D) r γ*C₁+2*margin D r
  refine ⟨max A₀ Y,hY.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hsh,e,hcost,hb]
    with s hy hy' hsh e hc hb j hj B
  have hu (i) (hi : i ≤ 2*K s) : ‖Couple.solve (H s).M (H s).b i‖ ≤
      C₁*(x s+y s^((3:ℝ)/2))*exp (γ*((i:ℤ)-K s).natAbs) := by
    have h := hb ((i:ℤ)-K s) (by omega)
    rwa [Spin.Sweep.estimate,sub_add_cancel,Int.toNat_natCast] at h
  have hx₀ : 0 ≤ x s := norm_nonneg _
  have hm {a : ℝ} (ha : a ≤ max A₀ Y) :
      a*exp (γ*((j:ℤ)-K s).natAbs)*(x s+y s^((3:ℝ)/2)) ≤ B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) (by positivity)
  exact ⟨(field (by omega) hd hD hr hγ (hγc.trans_le hc') hy hy' hx₀ h₁ hsh e hu j
    (by omega)).mono le_rfl le_rfl (hm (le_max_left _ _)),(hc j hj).mono (by positivity)
    le_rfl le_rfl (hm (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
