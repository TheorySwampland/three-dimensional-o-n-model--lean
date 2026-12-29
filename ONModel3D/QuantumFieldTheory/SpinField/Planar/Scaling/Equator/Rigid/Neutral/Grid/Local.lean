module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Compare

/-! One cap suffices at each retained order. Each fixed tuple can
be compared at its own arbitrarily late indices, without uniformity
in the lattice denominator or in the separation between insertions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions positions_twice)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {a : ℕ → Spacing} {m q : ℕ} {x z : Config 2 (m+m)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem surface_of_patch (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hm : 0 < m) (hz : Surface z)
    (h : ∀ᶠ y in 𝓝 z, Exact y → entry P (positions y) = entry Q y)
    (hx : Surface x) : entry P (positions x) = entry Q x := by
  have ha (y : Config 2 (m+m)) (hi : Function.Injective y) : AnalyticAt ℝ (entry P) y :=
    Reflect.analytic_channel (normalized_analytic hν hS hp hP) (signs m m) hi
  have hb (y : Config 2 (m+m)) (hi : Function.Injective y) : AnalyticAt ℝ (entry Q) y :=
    Reflect.analytic_channel (normalized_analytic hν hS hp hQ) (signs m m) hi
  refine hz.continue (by omega) ha hb ?_ hx
  filter_upwards [h.eventually_nhds] with y hy hs
  obtain ⟨w,ht,he⟩ := dense hs ⟨0,by omega⟩
  have hl := (hb y hs.1).continuousAt.tendsto.comp ht
  have hu := (ha _ hs.inverse.1).continuousAt.tendsto.comp
    ((UniqueCFT.Kelvin.hasFDerivAt_positions hs.away).continuousAt.tendsto.comp ht)
  refine tendsto_nhds_unique_of_eventuallyEq hu hl ?_
  filter_upwards [he,ht.eventually hy] with j hj hj'
  exact hj' hj

theorem surface_of_cap (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hm : 0 < m)
    (h : ∀ R : ℕ, 0 < R → ∀ X Y : Fin (m+m) → Site, Matching R X Y →
      Cap q R X → Cap q R Y → ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
        raw ν Y (scale R (a j)) ≤ (1+ε) * raw ν X (scale R (a j)))
    (hx : Surface x) : entry Q (positions x) = entry Q x := by
  obtain ⟨z,hz,hi,hc⟩ := frame q (m+m)
  have ht := (UniqueCFT.Kelvin.hasFDerivAt_positions hz.away).continuousAt.tendsto
  rw [hi] at ht
  refine surface_of_patch hν hS hp ⟨a,ha,hl⟩ ⟨a,ha,hl⟩ hm hz ?_ hx
  filter_upwards [hc.near,ht.eventually hc.near] with y hy hy' he
  obtain ⟨R,hR,X,Y,_,_,hX,hY,_⟩ := common he he
  have hcX := hX.cap hR hy
  have hcY := hY.cap hR hy'
  refine le_antisymm (Lift.compare hν hS hp ha hl hR hX hY he.1.1
    (h R hR X Y (hX.matching hY hR he.1) hcX hcY)) ?_
  have hx' : Lift R (positions (positions y)) X := by rwa [positions_twice]
  have hv := Lift.compare hν hS hp ha hl hR hY hx' he.1.inverse.1
    (h R hR Y X (hY.matching hx' hR he.1.inverse) hcY hcX)
  rwa [positions_twice] at hv

theorem measured_of_cap
    (h : ∃ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ R : ℕ, 0 < R → ∀ X Y : Fin (m+m) → Site,
      Matching R X Y → Cap q R X → Cap q R Y → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, raw ν Y k ≤ (1+ε) * raw ν X k) :
    Measured ν S p := by
  refine (measured_iff_mirrors hν hS hp).mpr ?_
  rintro Q ⟨a,ha,hl⟩
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro m ⟨⟨q,hq⟩,hm⟩ x hx
  exact surface_of_cap hν hS hp ha hl hm (q := q)
    (fun R hR X Y hxy hx' hy' ε hε =>
      ((scale_limit hR ha).eventually (hq R hR X Y hxy hx' hy' ε hε)).frequently) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
