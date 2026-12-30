module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Endpoint

/-! A common sequence of finite expressions gives one formal
representative for every truncation at once. Apply this to the joint
kernel and each output of an ordinary cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}

open UniqueCFT.Rigidity.Arc (Jet read_box)
open Smooth (localProduct)

theorem recover (w : ℕ → R) (y : ∀ N : ℕ, QuotientRing (Fin r) a.drift N)
    (h : ∀ n (L : Dual ℝ (QuotientRing (Fin r) a.drift n)),
      Tendsto (fun k => L (a.eval n (w k))) atTop (𝓝 (L (y n)))) :
    ∃ z : R, ∀ n, a.eval n z = y n := by
  let J := Σ n, Dual ℝ (QuotientRing (Fin r) a.drift n)
  let pack : ((Fin r →₀ ℕ) → ℝ) →ₗ[ℝ] R :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F (j : J) := j.2.comp ((a.eval j.1).toLinearMap.comp pack)
  have hs (j : J) : ∃ s : Finset (Fin r →₀ ℕ), ∀ z, (∀ i ∈ s, z i = 0) → F j z = 0 := by
    refine ⟨Jet.box (Fin r) j.1,fun z hz => ?_⟩
    change j.2 (a.eval j.1 (pack z)) = 0
    rw [read_box _ (a.eval_tail _) (pack z),sum_eq_zero,map_zero]
    intro d hd
    rw [show coeff d (pack z) = 0 from hz d hd,map_zero,zero_mul]
  obtain ⟨z,hz⟩ := Letter.Scalar.recover F (fun j => j.2 (y j.1)) hs
    (fun n d => coeff d (w n)) (fun j => h j.1 j.2)
  refine ⟨pack z,fun n => sub_eq_zero.mp ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  exact hz ⟨n,L⟩

variable (h : Available s) (P : Fin q → Label s) {x : Cloud q} (hx : Function.Injective x)
include h hx

theorem kernel_series :
    ∃ z : R, ∀ n, a.eval n z = kernel a n P (region x) := by
  refine recover a (fun k => reading s.dynamics.Q (localProduct s (batch P k) (snap m k x)))
    _ (fun n L => ?_)
  exact Smooth.kernel_tendsto a n h P L (show region x ∈ separated q from hx)

theorem output_series (V : Spectrum s T) {e : ℝ} (i : Band.EnergyIndex v T e) :
    ∃ z : R, ∀ n, a.eval n z = outputKernel a n V i P (region x) := by
  refine recover a (fun k => (V.dual e).row i
    (((Selection.Return.Local.posterior s)^k) (localProduct s (batch P k) (snap m k x))))
    _ (fun n L => ?_)
  exact Smooth.output_tendsto a n V h i P L (show region x ∈ separated q from hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
