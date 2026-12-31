module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Ordinary

/-! The full real block step decays absolutely on the invariant kernel of all modes through degree three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Letter.Packet (Absolute Controlled Retraction invisible)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Restart.Layer (advance block)
open Band (readings Spectrum)
open Meet.Reading
open scoped ENNReal

local notation "Sym₀" => v.U.reynolds v.fixed
local notation "P₀" => advance v.homogeneous v.estimates

theorem mean_zero {x : regular v.fixed} (hx : readings v 3 x = 0) :
    Meet.Restart.Layer.average v.fixed x = 0 := by
  let m₀ := Meet.Restart.Layer.average v.fixed
  have hc : Controlled m₀ := Letter.Period.Local.Control.mean v.fixed
  have ht := (read_absolute (v := v) hc (Band.absolute v le_rfl x hx)).tendsto_atTop_zero
  have hi (n : ℕ) : ‖m₀ x‖ ≤ ‖m₀ ((atEnergy 3 v ^ n) x)‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,atEnergy,LinearMap.smul_apply,map_smul]
      unfold m₀
      rw [Meet.Restart.Layer.reverse_mean,norm_smul,Real.norm_of_nonneg (show 0 ≤ (width m:ℝ)^(3:ℝ) by positivity)]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_rpow (one_le_two.trans v.wide.le) (by norm_num : 0 ≤ (3:ℝ))))
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hi)

theorem retraction (v : Model Q Δ m A) : Retraction (v.U.reynolds v.fixed) := by
  refine ⟨fun x => v.U.reynolds_fixed v.fixed _ (fun g => v.U.reynolds_invariant v.fixed g x),
    ?_,fun _ _ hx => local_average hx,?_⟩
  · refine ⟨(Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, v.U.operator g,fun x => ?_⟩
    rw [_root_.smul_apply,_root_.sum_apply,v.U.reynolds_apply,
      Submodule.coe_smul_of_tower,Submodule.coe_sum]
    rfl
  intro p hp
  exact ⟨1,zero_le_one,fun x => (v.U.reynolds_bound v.fixed
    (by exact_mod_cast (by omega : 1 ≤ p)) (by simp) x).trans_eq (one_mul _).symm⟩

def detector (v : Model Q Δ m A) := (readings v 3).comp (v.U.reynolds v.fixed)

theorem controlled (v : Model Q Δ m A) : Controlled (detector v) :=
  (extends_admits (v := v) (retraction v).extends_L2).input
    (f := fun x => ‖readings v 3 x‖) (Band.readings_controlled v 3)

theorem high_decay {x : regular v.fixed} (hs : Sym₀ x = x) (hx : readings v 3 x = 0) :
    Absolute fun n : ℕ => (P₀^n) x := by
  have hi : invisible Sym₀ (detector v) ⊆ v.remainder := by
    intro y hy
    have h : readings v 3 y = 0 := by
      rw [← hy.1]
      exact hy.2
    refine ⟨⟨mean_zero h,fun g => ?_⟩,fun _ _ he => Band.readings_high v 3 he h⟩
    rw [← hy.1]
    exact v.U.reynolds_invariant v.fixed g _
  exact (v.decays hi).absolute v.spatial
    (Letter.Packet.extends_advance v.homogeneous v.estimates) (retraction v)
    (controlled v) (fun y => by rw [detector,LinearMap.comp_apply,
      LinearMap.comp_apply,(retraction v).square]) ⟨hs,by rw [detector,LinearMap.comp_apply,hs,hx]⟩

include a in
theorem high_step (V : Spectrum s 3) {x : regular v.fixed} (hx : readings v 3 x = 0) :
    readings v 3 (P₀ x) = 0 := by
  apply V.reverse_kernel
  rw [block,LinearMap.sum_apply,map_sum]
  exact sum_eq_zero fun i _ => V.shift_kernel a i hx

theorem projected (v : Model Q Δ m A) :
    ∃ D : Module.End ℝ (regular v.fixed),
    ∃ J : (Band.ModeIndex Q Δ 3 → ℝ) →ₗ[ℝ] regular v.fixed,
      Admits D ∧ (∀ x, (v.U.reynolds v.fixed) (D x) = D x) ∧ (∀ x, readings v 3 (D x) = 0) ∧
      ∀ x, (v.U.reynolds v.fixed) x = x → D x = x - J (readings v 3 x) := by
  obtain ⟨_,K,_,hk⟩ := exact_frame (v := v) (controlled v)
  let J := ((v.U.reynolds v.fixed)).comp K
  let D := (v.U.reynolds v.fixed) - J.comp (detector v)
  refine ⟨D,J,(extends_admits (retraction v).extends_L2).sub (finite_admits (controlled v) J),
    ?_,?_,?_⟩
  · intro x
    simp only [D,J,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,(retraction v).square]
  · intro x
    simp only [D,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,sub_eq_zero]
    simpa only [J,detector,LinearMap.comp_apply] using (hk x).symm
  intro x hx
  simp only [D,LinearMap.sub_apply,LinearMap.comp_apply,detector,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
