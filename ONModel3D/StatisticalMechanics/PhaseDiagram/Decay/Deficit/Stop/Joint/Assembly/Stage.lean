module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Apply

/-! Deterministic conditions chosen in order at the observation scale, box radius and report count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open Filter MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover Closed fee reserve thickness radius pairRadius tiny)
open Joint.Control (Setup Prepared SettingAt fixed Many shrink initialCost)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R J K m n h : ℕ} {A s τ C p δ D κ b c d a Z : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s (thickness n) R) K}
  {𝒯 : Test i j ν R (firstOrder κ n) J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {F : Factor A C p} {E : Setup 𝒯 g m (pairRadius κ n)}
  {f : ℕ → Record K → Prop}

local notation "r₀" => atScale κ b δ n h
local notation "g₁" => One.rate P (unit i j ν R)

variable {Y : ℝ}

/-- Conditions imposed before the terminal strength and the radius of the record. -/
structure Stage (F : Factor A C p) (κ b c δ d D a Z : ℝ) (n h : ℕ) : Prop where
  large : 240 ≤ n
  power : 0 < κ
  high : 1 ≤ A
  moment : 2 ≤ p
  mark : 0 < δ
  small : δ ≤ 1/10^5
  rank : 10^11 ≤ A*δ
  product : 4 ≤ δ*p
  improvement : 20 ≤ p*κ/10^5
  first : 10 ≤ firstOrder κ n
  floor : (2:ℝ)^(A+1) ≤ firstOrder κ n
  fit : Fits F (atScale κ b δ n h) (firstOrder κ n)
  opening : initialCost κ c n ≤ 10 * (atScale κ b δ n h).k
  cheap : Slice.Cheap (firstOrder κ n) A d D ((atScale κ b δ n h).x^2)
  allowance : 0 ≤ a
  room : Joint.Last.Room a (pairRadius κ n)
  matrix : Prepared n κ A p δ d D 1 (1/10^10) Z c a C
  paired : ∀ R J : ℕ, ∀ᶠ m : ℕ in atTop, PairAt (atScale κ b δ n h) A C p δ Z
    (firstOrder κ n) J R m

/-- The remaining conditions at one record. -/
structure Ready (F : Factor A C p) (κ b c δ d D a Z : ℝ) (n h J R m : ℕ) (Y : ℝ) : Prop
    extends Stage F κ b c δ d D a Z n h where
  geometry : n ≤ R
  last : J = lastOrder A R
  trunc : firstOrder κ n ≤ J
  scale : 1 ≤ Y
  height : ((J:ℝ)+7)^(A/2) ≤ R+1
  many : 2*J ≤ m
  volume : (2*R+1)^3 ≤ m
  matrixMany : Many R J m (pairRadius κ n) 1 δ
  face : Joint.Last.Small R Y m
  edge : Slice.Small R J (firstOrder κ n) m d (radius κ n) δ ((atScale κ b δ n h).x^2)
  mixed : One.Tiny J (firstOrder κ n) R m A (radius κ n) δ (atScale κ b δ n h).x
  price : PairAt (atScale κ b δ n h) A C p δ Z (firstOrder κ n) J R m

theorem Stage.ready (H : Stage F κ b c δ d D a Z n h) :
    ∀ᶠ R : ℕ in atTop, ∀ Y ≥ (1:ℝ),
      ∀ᶠ m : ℕ in atTop, Ready F κ b c δ d D a Z n h (lastOrder A R) R m Y := by
  have hA := zero_le_one.trans H.high
  filter_upwards [eventually_ge_atTop n,Joint.last_rank hA,
    (Joint.last_large hA).eventually_ge_atTop (firstOrder κ n)] with R hr ht hl Y hy
  let J := lastOrder A R
  let L := firstOrder κ n
  filter_upwards [eventually_ge_atTop (2*J),eventually_ge_atTop ((2*R+1)^3),
    Joint.Control.eventually_many R J (pairRadius κ n) 1 δ,
    Joint.Last.eventually_small R (zero_lt_one.trans_le hy),
    Slice.eventually_small R J L d (radius κ n) δ (pow_pos H.fit.extra 2),
    One.eventually_tiny J L R A (radius κ n) δ H.fit.extra,H.paired R J]
    with m hm hv hn hf hs hmix hp
  exact ⟨H,hr,rfl,hl,hy,ht,hm,hv,hn,hf,hs,hmix,hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
