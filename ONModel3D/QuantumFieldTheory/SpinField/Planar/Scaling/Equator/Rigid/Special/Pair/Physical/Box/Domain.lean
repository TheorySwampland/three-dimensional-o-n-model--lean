module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! Bound the moving cells and pass to their limit away from the origin and the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box

open Critical Filter NonGaussian Collision MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ → ℕ} {ε : ℝ}

def charge (ν : State) (z : UnitFn) (ε : ℝ) (n : ℕ) :=
  clipped ν z (mesh n) (2 * ⌊(n:ℝ)*ε⌋₊)

theorem radius_limit (hn : Tendsto n atTop atTop) (hε : 0 < ε) :
    Tendsto (fun i => (mesh (n i)).val * ((2 * ⌊(n i:ℝ)*ε⌋₊ : ℕ):ℝ)) atTop (𝓝 (2*ε)) := by
  have he := (tendsto_nat_floor_mul_div_atTop hε.le).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  refine (he.const_mul 2).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,mesh_val hi,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (n i:ℝ),div_eq_mul_inv,mul_comm ((n i:ℝ)⁻¹),mul_assoc]

theorem charge_support (hn : Tendsto n atTop atTop) (hε : 0 < ε) (ν : State) (z : UnitFn) :
    ∀ᶠ i in atTop, ∀ x ∉ Metric.ball (0 : Point 2) (2*ε+2), charge ν z ε (n i) x = 0 := by
  filter_upwards [(radius_limit hn hε).eventually_lt_const (lt_add_one _),
    (mesh_vanishing.comp hn).eventually_le_const zero_lt_one] with i hr hu x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  rw [charge,clipped,ite_eq_right]
  intro he
  have ha := (inside.mp he).trans_lt hr
  have hb := norm_le_norm_sub_add x (rounded (mesh (n i)) x)
  rw [norm_sub_rev,← dist_eq_norm] at hb
  exact hx (by linarith only [hb,ha,(rounded_dist (mesh (n i)) x).trans hu])

theorem charge_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hε : 0 < ε) {x : Point 2} (hx : x ≠ 0) (hb : ‖x‖ ≠ 2*ε) :
    Tendsto (fun i => charge ν (probeUnit ν S p) ε (n i) x) atTop
      (𝓝 ((Metric.closedBall 0 (2*ε)).indicator (fun u => 2 * line Q (Interaction.radius u)) x)) := by
  have ha := mesh_vanishing.comp hn
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,ha,hl⟩
  have hr := radius_limit hn hε
  have hx' := ((tendsto_rounded x).comp (Ratio.tendsto_atBot_of_vanishing ha)).norm
  rcases hb.lt_or_gt with hlt | hgt
  · have hm : x ∈ Metric.closedBall 0 (2*ε) := by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hlt.le
    rw [Set.indicator_of_mem hm]
    have ht := Magnetic.grid_limit hν hS hp ha hl hx
    rw [radial hν hS hp hQ hx,sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hx'.eventually_lt hr hlt] with i hi
    exact (ite_eq_left (inside.mpr hi.le)).symm
  · have hm : x ∉ Metric.closedBall 0 (2*ε) := by
      rw [Metric.mem_closedBall,dist_zero_right]; exact not_le.mpr hgt
    rw [Set.indicator_of_notMem hm]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually_lt hx' hgt] with i hi
    exact (ite_eq_right (mt inside.mp (not_le.mpr hi))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box
end
