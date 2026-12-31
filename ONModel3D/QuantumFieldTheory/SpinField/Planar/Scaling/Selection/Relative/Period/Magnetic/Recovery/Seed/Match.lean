module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Component

/-! All low rows of a regular test at a fixed finite order can be matched inside one common box. -/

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

open Letter.Packet (Controlled Localized piece piece_local frame)
open Letter.Period.Local.Control (Bound)
open Band (Spectrum EnergyIndex levels)
open Meet.Reading.Orbit.Moment (size_nonneg)

theorem exact_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : regular v.fixed →ₗ[ℝ] E} (hJ : Controlled J) :
    ∃ (N : ℕ) (D : E →ₗ[ℝ] regular v.fixed), (∀ v, Localized N (D v)) ∧
      ∀ x, J (D (J x)) = J x := by
  obtain ⟨N,D,hd,he⟩ := frame J
  refine ⟨N,D,hd,fun x => ?_⟩
  have hu := hJ.read_sum x
  have hh := (J.comp D).toContinuousLinearMap.hasSum hu
  exact hh.unique (hu.congr_fun fun n => he n _ (piece_local x n))

theorem family_control {ι : Type} [Fintype ι] (f : ι → Dual ℝ (regular v.fixed))
    (h : ∀ i, Controlled (f i)) : Controlled (LinearMap.pi f) := by
  have hh (i : ι) : Bound fun x => ‖f i x‖ := h i
  obtain ⟨k,p,hp,C,hC,hb⟩ := Bound.sum (I := univ) (fun i _ => hh i)
  refine ⟨k,p,hp,C,hC,fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (size_nonneg ..))).mpr fun i => ?_
  exact (single_le_sum (f := fun j => ‖f j x‖) (fun j _ => norm_nonneg _)
    (mem_univ i)).trans (hb x)

theorem correction (V : Spectrum s 3) :
    ∃ (N : ℕ) (D : Module.End ℝ (regular v.fixed)), (∀ x, Localized N (D x)) ∧
      ∀ (d : ℝ) (i : EnergyIndex v 3 d) (c : Fin r →₀ ℕ), c ∈ Jet.box (Fin r) M →
        ∀ x, (V.dual d).coefficient i c (D x) = (V.dual d).coefficient i c x := by
  let I := (Σ d : ↥(levels v 3), EnergyIndex v 3 d.val) × ↥(Jet.box (Fin r) M)
  let F (i : I) := (V.dual i.1.1.val).coefficient i.1.2 i.2.val
  have h (i : I) : Controlled (F i) :=
    (V.dual _).controlled V.cutoff (Band.level_range i.1.1.property).2 V.outside V.inside
      i.1.2 i.2.val
  obtain ⟨N,D,hd,he⟩ := exact_frame (v := v) (family_control (v := v) F h)
  exact ⟨N,D.comp (LinearMap.pi F),fun x => hd _,fun d i c hc x =>
    congrFun (he x) (⟨⟨d,Band.level_mem i⟩,i⟩,⟨c,hc⟩)⟩

theorem match_rows (V : Spectrum s 3) :
    ∃ (N : ℕ) (D : Module.End ℝ (regular v.fixed)), (∀ x, Localized N (D x)) ∧
      ∀ (x : Test) (d : ℝ) (i : EnergyIndex v 3 d),
        V.entry a M i (linear D x) = V.entry a M i x := by
  obtain ⟨N,D,hd,he⟩ := correction M V
  refine ⟨N,D,hd,fun x d i => ?_⟩
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero,V.entry_sum,V.entry_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [Letter.Period.Mark.Slice.read_linear,he d i c hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
