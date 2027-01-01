module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Place
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The late threshold is independent of the physical radius and all optical
parameters. It also covers the frames used by the time delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

theorem Well.wide (h : Well s m) (hb : 0 < b) : Wide s m b := by
  obtain ⟨N,C,hC,R₀,hR,hh⟩ := h.placement hb
  refine ⟨1/4,by norm_num,1,le_rfl,fun r hr => Eventually.of_forall fun _ =>
    ⟨C,hC,R₀,hR,(long s (8+2*N)).mono ?_⟩⟩
  intro z hz hm M F hF ht hρ
  have hi := hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le
    (by norm_num : (1:ℝ)/4 ≤ 1))
  have ho := hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le
    (by norm_num : (1:ℝ)/4 ≤ 1))
  have h₁ := hr.field.2.trans (mul_le_of_le_one_left hr.inner.1.le
    (by norm_num : (1:ℝ)/4 ≤ 1))
  refine hh F hF hρ ⟨hz,by linarith only [hm,Nat.cast_nonneg (α := ℝ) N],?_,
    h₁.trans (hi.trans (ho.trans hr.exponent.2)),ht⟩
  exact le_trans (by linarith only [hm]) (add_one_le_exp _)

theorem Well.screens (h : Well s m) (hb : 0 < b) : Screens s m b := by
  obtain ⟨δ,hδ,C₀,hC₀,hh⟩ := h.wide hb
  refine ⟨δ,hδ,C₀,hC₀,fun r hr => ?_⟩
  filter_upwards [hh r hr] with γ he
  obtain ⟨C,hC,R,hR,hu⟩ := he
  refine ⟨C,hC,R,hR,(hu.and (long s 0)).mono ?_⟩
  intro z _ hz
  have hv : (s.window r z.L z.R z.j).v ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hr.exponent.1.le) hz.2)⟩
  exact hz.1 (s.frame r z.L z.R z.j) rfl (by
    change |(z.j:ℝ)-z.j| ≤ _
    rw [sub_self,abs_zero]
    exact div_nonneg hz.2 (by norm_num))
    ⟨pow_pos hv.1 _,pow_le_one₀ hv.1.le hv.2⟩

theorem Well.reduce {n : ℕ} (h : Well s m) (hn : n ≤ m) : Well s n := by
  obtain ⟨K,hK,N,h⟩ := h
  refine ⟨K,hK,N,fun q hq => ?_⟩
  obtain ⟨C,hC,hc⟩ := h q hq
  refine ⟨C,hC,fun d hd i hi he δ hδ a ha hb => ?_⟩
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  exact (hc d hd i hi he δ hδ a ha hb).mono fun _ hΩ =>
    Source.Strong.screened_mono hΩ (div_le_div_of_nonneg_left hC.le
      (pow_pos (zero_lt_one.trans_le hp) _) (pow_le_pow_right₀ hp hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
