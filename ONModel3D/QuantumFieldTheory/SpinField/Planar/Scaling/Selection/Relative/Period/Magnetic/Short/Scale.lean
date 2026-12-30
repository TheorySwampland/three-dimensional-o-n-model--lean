module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Split

/-! A scalar change of each input label contributes one factor
per leg to every joint kernel and output layer. -/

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

def Scaled (t : B) (x y : Test) : Prop :=
  ∀ H : Test →ₗ[R] R, a.eval M (H x) = t * a.eval M (H y)

def Advances (t : B) (P : Label s) : Prop :=
  ∀ n, Scaled a M t (P.advance.input n) (P.input n)

open Pair (multiplySeries)

variable {a M} {t : QuotientRing (Fin r) a.drift M}

theorem Scaled.group {f g : Fin q → Series (Fin r) (regular v.fixed)}
    (h : ∀ i, Scaled a M t (f i) (g i)) (J : List (Fin q)) (w : Fin q → Site) :
    Scaled a M (t^J.length) (groupedSeries s J f w) (groupedSeries s J g w) := by
  intro H
  induction J generalizing H with
  | nil => rw [List.length_nil,pow_zero,one_mul]; rfl
  | cons i J ih =>
    let x := groupedSeries s J f w
    let z := linear (S (w i)) (g i)
    have h₁ := h i ((H.comp (multiplySeries x)).comp (linear (S (w i))))
    have h₂ := ih (H.comp (multiplySeries z))
    simp only [LinearMap.comp_apply,Pair.multiplySeries_apply] at h₁ h₂
    rw [LocalTest.blend_comm x,LocalTest.blend_comm x] at h₁
    rw [Product.groupedSeries_cons,Product.groupedSeries_cons,h₁,h₂,List.length_cons,
      pow_succ',mul_assoc]

theorem scaled_product {P Q : Fin q → Label s} (h : ∀ i n,
    Scaled a M t ((P i).input n) ((Q i).input n)) (n : ℕ) (z : Mesh q) :
    Scaled a M (t^q) (Smooth.localProduct s (batch P n) z)
      (Smooth.localProduct s (batch Q n) z) := by
  have hh := Scaled.group (s := s) (f := batch P n) (g := batch Q n)
    (fun i => h i n) (indices q) (sites z)
  rwa [show (indices q).length = q by simp [indices]] at hh

variable (h : Available s) {x : Cloud q}

include h

theorem kernel_scaled {P Q : Fin q → Label s}
    (he : ∀ i n, Scaled a M t ((P i).input n) ((Q i).input n)) (hx : Function.Injective x) :
    kernel a M P (region x) = t^q * kernel a M Q (region x) := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hs : region x ∈ separated q := hx
  refine tendsto_nhds_unique (Smooth.kernel_tendsto a M h P L hs)
    ((Smooth.kernel_tendsto a M h Q (L.comp (LinearMap.mulLeft ℝ (t^q))) hs).congr fun n => ?_)
  exact congrArg L (scaled_product he n (snap m n x) (reading s.dynamics.Q)).symm

theorem output_scaled (V : Spectrum s T) {e : ℝ} (j : Band.EnergyIndex v T e)
    {P Q : Fin q → Label s} (he : ∀ i n,
      Scaled a M t ((P i).input n) ((Q i).input n)) (hx : Function.Injective x) :
    outputKernel a M V j P (region x) = t^q * outputKernel a M V j Q (region x) := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hs : region x ∈ separated q := hx
  refine tendsto_nhds_unique (Smooth.output_tendsto a M V h j P L hs)
    ((Smooth.output_tendsto a M V h j Q (L.comp (LinearMap.mulLeft ℝ (t^q))) hs).congr fun n => ?_)
  exact congrArg L (scaled_product he n (snap m n x)
    (((V.dual e).row j).comp ((Selection.Return.Local.posterior s)^n))).symm

theorem kernel_advance {P : Fin q → Label s}
    (he : ∀ i, Advances a M t (P i)) (hx : Function.Injective x) :
    kernel a M P (b • region x) = t^q * kernel a M P (region x) := by
  rw [Smooth.kernel_dilation a M h _ (show region x ∈ separated q from hx)]
  exact kernel_scaled h (fun i => he i) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
