module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All scale ratios, wall thresholds, and exponents for the
short-distance exchange can be selected before the frame,
source, local length and coefficient bounds are specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Critical MeasureTheory
open Rigid.Special.WallFilter (m)

structure Shell (ν : State) (B : ℝ) (g : Primitive.Control) where
  T : Rate ν
  P : Pricing ν B
  E : EvenWall ν
  K : ℝ
  D : ℝ
  N : ℕ
  Z : ℝ
  σ : ℝ
  η : ℝ
  edge : Edge K
  edge_pos : 0 < K
  separate : Shield.Separation D N
  layer_pos : 0 < Z
  layer : ∀ {F : Frame} {r : ℝ} {w : Site → ℝ},
    F.Radial r w → 0 < r → 128 ≤ r*exp F.t →
    IsBoundedObservable F.A → DependsOn F.A (box (Count.inner (exp F.t) r) : Set Site) →
    let n := Count.inner (exp F.t) r
    m (2*((4096*n:ℕ):ℝ)) (F.vectorLayer n w) ≤ Z * (r^4 * (prediction F.A n)^2)
  holder : σ ∈ Ioc 0 T.E.α
  small : η ∈ Ioc 0 (1/16)
  reserve : 16*σ ≤ η
  even : 1+3*η ≤ E.p
  polar : 2+3*η ≤ 2+g.c

variable {ν : State} {B : ℝ} {g : Primitive.Control}

theorem shell (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) (g : Primitive.Control)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ S : Shell ν B g, S.σ ≤ s ∧ S.η ≤ t := by
  obtain ⟨T⟩ := rate hν
  obtain ⟨P⟩ := pricing hν hB
  obtain ⟨E⟩ := evenWall hν
  obtain ⟨K,hK,he⟩ := edge
  obtain ⟨D,N,hd⟩ := Shield.separation ν
  obtain ⟨Z,hZ,hz⟩ := vectorLayer_price
  let η := min t (min (1/16) (min ((E.p-1)/3) (g.c/3)))
  have hη : 0 < η := lt_min ht (lt_min (by norm_num)
    (lt_min (div_pos (sub_pos.mpr E.power.1) (by norm_num)) (div_pos g.rate (by norm_num))))
  let σ := min s (min T.E.α (η/16))
  have hσ : 0 < σ := lt_min hs (lt_min T.E.test.gain (by positivity))
  have h₀ : σ ≤ η/16 := (min_le_right ..).trans (min_le_right ..)
  have h₁ : η ≤ 1/16 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : η ≤ min ((E.p-1)/3) (g.c/3) := (min_le_right ..).trans (min_le_right ..)
  exact ⟨⟨T,P,E,K,D,N,Z,σ,η,he,hK,hd,hZ,hz,⟨hσ,(min_le_right ..).trans (min_le_left ..)⟩,
    ⟨hη,h₁⟩,by linarith only [h₀],
    by linarith only [h₂.trans (min_le_left ..)],by linarith only [h₂.trans (min_le_right ..)]⟩,
    min_le_left ..,min_le_left ..⟩

namespace Shell

variable (S : Shell ν B g)

def δ : ℝ := 1/10000000
def μ := δ/S.T.margin
def W := 8192*((S.E.k:ℝ)+2)

theorem gap : S.η ∈ Ioc (0:ℝ) (1/16) :=
  S.small

theorem ratio : S.T.margin*S.μ = δ :=
  mul_div_cancel₀ _ (by linarith only [S.T.margin_ge] : S.T.margin ≠ 0)

theorem fraction : S.μ ∈ Ioc (0:ℝ) δ := by
  have hm : 0 < S.T.margin := by linarith only [S.T.margin_ge]
  exact ⟨div_pos (by unfold δ; norm_num) hm,div_le_self (by unfold δ; norm_num)
    (by linarith only [S.T.margin_ge])⟩

theorem wide : 8192*(S.E.k:ℝ) ≤ S.W ∧ 8192*(2:ℝ) ≤ S.W := by
  unfold W
  constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) S.E.k]

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
