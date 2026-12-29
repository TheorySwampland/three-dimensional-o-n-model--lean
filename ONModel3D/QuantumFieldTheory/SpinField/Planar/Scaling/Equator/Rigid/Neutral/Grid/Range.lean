module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Measured

/-! The upper and lower readings at a single integer tuple and its
inverse. A cap may be selected separately at each retained order.
The reference for every word is the same two-point dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open QFTInfra.WightmanAxiom (JointDistribution)
open UniqueCFT.Kelvin (positions positions_twice)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {m q : ℕ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)

include hν hS

theorem mixed (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hm : 0 < m)
    (h : ∀ R : ℕ, 0 < R → ∀ X Y : Fin (m+m) → Site, Matching R X Y →
      Cap q R X → Cap q R Y →
        limsup (quotient ν R Y) atTop ≤ liminf (quotient ν R X) atTop)
    {x : Config 2 (m+m)} (hx : Surface x) : entry P (positions x) = entry Q x := by
  obtain ⟨z,hz,hi,hc⟩ := frame q (m+m)
  have ht := (UniqueCFT.Kelvin.hasFDerivAt_positions hz.away).continuousAt.tendsto
  rw [hi] at ht
  refine surface_of_patch hν hS hp hP hQ hm hz ?_ hx
  filter_upwards [hc.near,ht.eventually hc.near] with y hy hy' he
  obtain ⟨R,hR,X,Y,_,_,hX,hY,_⟩ := common he he
  have hu := hX.interval hν hS hp hQ hR he.1.1
  have hv := hY.interval hν hS hp hP hR he.1.inverse.1
  have hcX := hX.cap hR hy
  have hcY := hY.cap hR hy'
  have hx' : Lift R (positions (positions y)) X := by rwa [positions_twice]
  have h₁ := h R hR X Y (hX.matching hY hR he.1) hcX hcY
  have h₂ := h R hR Y X (hY.matching hx' hR he.1.inverse) hcY hcX
  exact le_antisymm (EReal.coe_le_coe_iff.mp (hv.2.trans (h₁.trans hu.1)))
    (EReal.coe_le_coe_iff.mp (hu.2.trans (h₂.trans hv.1)))

theorem criterion :
    (∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ) ↔
    ∃ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ R : ℕ, 0 < R → ∀ X Y : Fin (m+m) → Site,
      Matching R X Y → Cap q R X → Cap q R Y →
        limsup (quotient ν R Y) atTop ≤ liminf (quotient ν R X) atTop := by
  constructor
  · intro h
    have ha := vanishing_reciprocal (r := Nat.succ)
      (fun _ _ h => Nat.succ_lt_succ h) Nat.succ_pos
    obtain ⟨⟨Q,hQ⟩,hw⟩ := (ConformalFieldTheory.measured_iff hν hS plateau_ne_zero ha).mp h
    have hu : Q ∈ clusterLaws ν S plateau := by rw [hQ]; exact Set.mem_singleton _
    have hh : (clusterLaws ν S plateau).Subsingleton := by rw [hQ]; exact Set.subsingleton_singleton
    obtain ⟨_,_,hc⟩ := (measured_iff hν hS plateau_ne_zero).mp hw Q hu
    refine (Eventually.of_forall fun m => ?_).frequently
    refine ⟨0,fun R hR X Y hxy _ _ => ?_⟩
    obtain ⟨x,hx,hX,hY⟩ := hxy.recover hR
    rw [(hY.converges hν hS plateau_ne_zero hu hh hR hx.inverse.1).limsup_eq,
      (hX.converges hν hS plateau_ne_zero hu hh hR hx.1).liminf_eq,surface_of_conformal hc hx]
  intro h
  suffices hF : Family ν S plateau from hF.resolve hν hS plateau_ne_zero
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro m ⟨⟨q,hq⟩,hm⟩ P hP _ Q hQ _ x y hx hy
  rw [mixed hν hS plateau_ne_zero hP hQ hm hq hx,
    mixed hν hS plateau_ne_zero hP hQ hm hq hy,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
