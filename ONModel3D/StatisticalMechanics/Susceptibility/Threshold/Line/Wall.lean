module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Symmetry
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Far
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Uniform
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Apply the projection estimate with an empty list of spatial averages.
The initial moment estimate already controls every local reading. The
two remote readings use the same projection and comparison measure. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter PhaseDiagram QuantumFieldTheory.SpinField Synchronous
open Critical Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Detect (freeCube)
open Direction (moment)

local notation "μ" => XY.freeState betaChi

variable {N J : ℕ → ℕ} {U : ℕ → Reading} {F : ℕ → Determinant.Frame}
    {A C d : ℝ} {s : Rate} {n : ℕ}

theorem action (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)
    (hJ : Tendsto J atTop atTop) (h : Moment.Control betaChi n A)
    (hc : s.M = 2*A) (hd : Detector μ N J U F d C)
    (ha : Gap.Input (grid μ N U) s J (test μ N s)) :
    Local betaChi F J (grid μ N U) (test μ N s) [] (fun _ => 1) (128:ℕ)
      (fun i => freeCube betaChi (2^s.t*N i))
      (fun i V => DependsOn V (box (2^s.t*N i) : Set Site)) d C := by
  refine ⟨NonGaussian.Threshold.betaChi_pos.le,hd.scale,hd.cost,
    .of_forall fun _ => Nat.one_pos,?_,?_,?_,?_⟩
  · filter_upwards [hd.far,ha.history,hJ.eventually_ge_atTop s.t] with i hi hr hj
    exact ⟨hr.positive hj le_rfl,hi.2.2.2.2⟩
  · obtain ⟨K,hK,hp⟩ := ha.projection
    refine ⟨K,hK,?_⟩
    filter_upwards [hp,hJ.eventually_ge_atTop s.t] with i hi hj
    exact fun V hv => hi V hv _ hj le_rfl
  · filter_upwards [hd.far,hLate.eventually_ge_atTop n] with i hi hn V hV
    exact represent h hc (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))) hV hi.1
  filter_upwards [hd.far] with i hi
  exact exterior (hN i) hi.2.1 hi.2.2.1

theorem action_difference (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)
    (hJ : Tendsto J atTop atTop) (h : Moment.Control betaChi n A)
    (hc : s.M = 2*A) (hd : Detector μ N J U F d C)
    (ha : Gap.Input (grid μ N U) s J (test μ N s)) :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ j : Fin 3, ∀ V : Reading,
      DependsOn V (box (2^s.t*N i) : Set Site) →
        |(F i).ell betaChi (moveBy (Pi.single j 1) V) - (F i).ell betaChi V| ≤
          K / N i * moment (freeCube betaChi (2^s.t*N i)) (128:ℕ) V := by
  have hl := action hN hLate hJ h hc hd ha
  let allow := fun (_ : ℕ) (z : Site) => ∃ j : Fin 3, z = Pi.single j 1
  let price := fun (i : ℕ) (_ : Site) => (N i : ℝ)⁻¹
  suffices ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ z, allow i z → ∀ V : Reading,
      DependsOn V (box (2^s.t*N i) : Set Site) →
        |(F i).ell betaChi (moveBy z V) - (F i).ell betaChi V| ≤
          K * price i z * moment (freeCube betaChi (2^s.t*N i)) (128:ℕ) V by
    obtain ⟨K,hK,hk⟩ := this
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with i hi j V hv
    rw [div_eq_mul_inv]
    exact hi _ ⟨j,rfl⟩ V hv
  refine hl.difference (allow := allow) (price := price) ?_ ?_
  · filter_upwards [hd.far] with i hi z hz
    obtain ⟨j,rfl⟩ := hz
    exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _),exterior_difference
      (XY.freeState_stationary hl.nonneg) (hN i) hi.2.1 j (hi.2.2.2.1 j)⟩
  filter_upwards [hd.far,hLate.eventually_ge_atTop n] with i hi hn z _ V hv
  exact represent h hc (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))) hv
    (backward_scalar hi.1 z)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
