module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Pilot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A chart model only has to agree with the actual domain inside
the pivot disk. A distant clipping side can therefore be omitted
when it lies above the roof throughout that disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Biarc Pivot Pivot.Curve
open Strong.Hinge (arc Paid)
open Refined.Cell (rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {c : Fin 4 → Curve} {A : Set ℂ} {r l s d g u C : ℝ}

theorem graph (p : Curve.Pattern c A) (h : ∀ i, Turn.Support (c i) r)
    (hs : 0 < s) (h₁ : A ∩ ball 0 (2*s) = arc (axis 0) 0 ∩ ball 0 (2*s))
    (ht : |l| ≤ 1/10^16) : Shallow A r ∧ Thin (swing A l) r := by
  obtain ⟨hz,hz'⟩ := origin (by norm_num) hs h₁
  obtain ⟨hi,hj⟩ := high_low p h hz hz'
  have hr := (h 0).scale
  have hh (z : ℂ) (hu : ‖z‖ < r) : ‖z‖ < 2*r := by linarith only [hu,hr.1]
  constructor
  · constructor
    · intro z hu hn
      linarith only [hj z hn (hh z hu),norm_nonneg z]
    · intro z hu hn
      linarith only [hi z hn (hh z hu),norm_nonneg z]
    intro z hu hn w hv hn'
    linarith only [slope p h hn hn' (hh z hu) (hh w hv),norm_nonneg (z-w)]
  have hd (z : ℂ) : |(spin (-l) z).im-z.im| ≤ (1/10^16)*‖z‖ := by
    have hd := spin_delta_im (-l) z
    rw [abs_neg] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  constructor
  · intro z hz hu
    have hk := hi (spin (-l) z) hz (by rwa [spin_norm])
    rw [spin_norm] at hk
    linarith only [hk,(abs_le.mp (hd z)).1,norm_nonneg z]
  intro z hz hu
  have hk := hj (spin (-l) z) hz (by rwa [spin_norm])
  rw [spin_norm] at hk
  linarith only [hk,(abs_le.mp (hd z)).2,norm_nonneg z]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {f : Frame} {D Y : Set Space}

local notation "𝓜" => planeNet G.net

theorem pilot (p : Curve.Pattern c A) (h : ∀ i, Turn.Support (c i) r)
    (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hC : 0 ≤ C) (hu : Pivot.Uniform x 𝓜 C)
    (hf : -(3/4:ℝ) ≤ f.base 0) (hy : Local f Y)
    (ht : l ∈ Icc (0:ℝ) (1/10^16)) (hs : s ∈ Ioc 0 r)
    (hg : 0 < g) (hg' : 10000000*g ≤ s)
    (h₀ : A ∩ ball 0 r = (chart f ⁻¹' D) ∩ ball 0 r) (ho : IsOpen A)
    (h₁ : A ∩ ball 0 (2*s) = arc (axis 0) 0 ∩ ball 0 (2*s))
    (he : (chart f ⁻¹' D) ∩ ball 0 (2*s) = arc (axis 0) 0 ∩ ball 0 (2*s))
    (h₂ : ∃ i, A ∩ sides r (r/10000) (-1) = (c i).lower ∩ sides r (r/10000) (-1))
    (hd : d ∈ Ioc 0 (l/4)) (ha : Disjoint (chart f ⁻¹' Y) (ball 0 (2*s)))
    (hw : Band A (chart f ⁻¹' Y) r d) (hp : Paid x 𝓜 (s/2) (4*g) 0 u) :
    Turn.Pilot x 𝓜 f D Y r l s g d u C := by
  have hsize : r ∈ Ioc (0:ℝ) (1/1000) := ⟨(h 0).scale.1,by linarith only [(h 0).scale.2]⟩
  have hl : |l| ≤ 1/10^16 := by rw [abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨hsh,hth⟩ := graph p h hs.1 h₁ hl
  have hz := (graph p h hs.1 h₁ (l := 0) (by norm_num)).2
  rw [swing_zero] at hz
  have hsw := rim_inter m (rim p h m hr (l := l) (by linarith only [hl]))
    (Refined.Cell.disk m 0 hsize.1)
  refine ⟨hf,hy,hsize,hs,ht,hd.1,hd.2,hg,hg',he,ha,hp,A,h₀,ho,hz,hsh,hsw,hw,?_⟩
  have hD := rim p h m hr (l := 0) (by norm_num)
  rw [swing_zero] at hD
  have hh : Pivot.Strip A (corridor r s) r l s g :=
    ⟨hsh,ho,corridor_open _ _,hsize,⟨ht.1,by linarith only [ht.2]⟩,hz,hth,
      fun _ => corridor_room hs.1,
      (ball_subset_ball (by linarith only [hg,hg'])).trans (corridor_pivot hs),
      hg,by linarith only [hg,hg'],hs.2⟩
  exact Orbit.Strip.cost hh ((pieces p h hs.1 h₁ h₂).route hh (by linarith only [ht.2]))
    m hr v hD (corridor_rim m hr hsize.1 s) hsw hu hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
