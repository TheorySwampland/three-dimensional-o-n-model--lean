module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! A linear section chooses representatives in the original formal
module. All their coefficients are finite-algebra measurements,
even when the original series has large coefficients in the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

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
local notation "b" => (width m:ℝ)

open Letter.Period.Mark
open Meet.Restart.Layer (average unitTest average_unit)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read_surjective)

theorem eval_surjective : Function.Surjective (a.eval M) := by
  intro z
  obtain ⟨p,rfl⟩ := read_surjective a.drift M z
  let u := fun i => Letter.column s.orthonormalBasis.toBasis a.detector _
    (Letter.Center.Test.words v.estimates s.dynamics.Q) i - C (a.offset i)
  have hu (i : Fin r) : constantCoeff (u i) = 0 := by
    have h := congrArg constantCoeff (a.left i)
    rwa [Letter.Period.subst_constant a.centered,constantCoeff_X] at h
  refine ⟨subst u p,?_⟩
  rw [StationaryCoordinates.eval,Letter.Period.atRoot_apply,undo a.centered hu a.left]

theorem exists_section :
    ∃ L : B →ₗ[ℝ] R, ∀ z, a.eval M (L z) = z := by
  obtain ⟨L,hL⟩ := (a.eval M).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (eval_surjective a M))
  exact ⟨L,fun z => DFunLike.congr_fun hL z⟩

def coordinate (c : Fin r →₀ ℕ) : Dual ℝ B :=
  (coeff c).comp (exists_section a M).choose

def representative (x : Test) : Test :=
  ofFn fun c => Slice.read (a.eval M) M (coordinate a M c) x

theorem term_representative (x : Test) (c : Fin r →₀ ℕ) :
    term c (representative a M x) = Slice.read (a.eval M) M (coordinate a M c) x :=
  rfl

def Agrees (x y : Test) : Prop :=
  ∀ J : Dual ℝ (regular v.fixed), a.eval M (evaluate J x) = a.eval M (evaluate J y)

theorem representative_agrees (x : Test) : Agrees a M (representative a M x) x := by
  intro J
  have h : evaluate J (representative a M x) =
      (exists_section a M).choose (a.eval M (evaluate J x)) := by
    apply MvPowerSeries.ext
    intro c
    rw [evaluate_coeff,term_representative,Slice.dual (a.eval M) (a.eval_tail M)]
    rfl
  rw [h,(exists_section a M).choose_spec]
namespace Agrees

variable {a M} {x y z w : Series (Fin r) (regular v.fixed)}

theorem refl (x : Test) : Agrees a M x x := fun _ => rfl

theorem symm (h : Agrees a M x y) : Agrees a M y x := fun J => (h J).symm

theorem trans (h : Agrees a M x y) (h' : Agrees a M y z) : Agrees a M x z :=
  fun J => (h J).trans (h' J)

theorem map (h : Agrees a M x y) (P : Module.End R Test) :
    Agrees a M (P x) (P y) := by
  intro J
  rw [Slice.scalar (a.eval M) (a.eval_tail M),Slice.scalar (a.eval M) (a.eval_tail M)]
  exact sum_congr rfl fun c _ => by rw [h]

theorem scalar (h : Agrees a M x y) (P : Test →ₗ[R] R) : a.eval M (P x) = a.eval M (P y) := by
  have he := h.map (P.smulRight (embed (unitTest v.estimates))) (average v.fixed)
  simpa only [LinearMap.smulRight_apply,evaluate_smul,evaluate_embed,average_unit,
    map_one,mul_one] using he

theorem sub (h : Agrees a M x y) (h' : Agrees a M z w) : Agrees a M (x-z) (y-w) := by
  intro J
  rw [map_sub,map_sub,map_sub,map_sub,h J,h' J]

theorem product (h : Agrees a M x y) (h' : Agrees a M z w) :
    Agrees a M (blend x z) (blend y w) := by
  have hx : Agrees a M (blend z x) (blend z y) :=
    h.map (LocalTest.operate (LocalTest.generator fun d => term d z))
  rw [LocalTest.blend_comm z x,LocalTest.blend_comm z y] at hx
  exact hx.trans (h'.map (LocalTest.operate (LocalTest.generator fun d => term d y)))

end Agrees

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
