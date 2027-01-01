module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Feedback
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The insertion row and ordinary test functional are read from the same exterior expansion. Linear combinations include sockets containing older marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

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


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)
    {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "W" => Spin.label u.spectrum u.seed
local notation "H" => u.read M φ
local notation "χ" => u.charge M

open Network.Flow (Fit)
open Letter.Period (Neutral)
open Network.Flow.Mark (panel gram Chain)
open Recovery.Letter.Restart.Symmetry (Group3)

variable {κ ι : Type} [Fintype κ] [Fintype ι] {F : Network.Flow.Frame κ}
    {D : Module.End J (κ → J)} (hD : ∀ y, gram F (u.read M φ) (D y) = y)
    (P : Matrix ι κ J) (R₀ : Matrix κ ι J) (Z : Matrix (Fin r) ι J)
    {p₀ l : ℕ} (hf : Fit F) (hp : 0 < p₀) (hl : 0 < l)
    (hd : F.ratio.val^p₀ = (width m:ℝ)^l)
local notation "C₀" => panel (J := J) F (u.read M φ) D hD
local notation "C₁" => Chain.weighted (panel (J := J) F (u.read M φ) D hD) (algebraMap ℝ J (F.ratio.val^3))

open Network.Flow.Mark (inside outside)

def Paired (O : Space J →ₗ[J] J) (z : I₃ → J) : Prop :=
  (O,z) ∈ Submodule.span J ((fun w => (view H w,row M u φ w)) '' {w | Exterior w})

theorem paired_word (O : Family) (ho : Exterior O) :
    Paired M u φ (view H O) (row M u φ O) :=
  Submodule.subset_span ⟨O,ho,rfl⟩

theorem paired_add {O V : Space J →ₗ[J] J} {z t : I₃ → J}
    (ho : Paired M u φ O z) (hv : Paired M u φ V t) :
    Paired M u φ (O+V) (z+t) := by
  unfold Paired at *
  exact Submodule.add_mem _ ho hv

theorem paired_smul {O : Space J →ₗ[J] J} {z : I₃ → J}
    (c : J) (ho : Paired M u φ O z) : Paired M u φ (c • O) (c • z) := by
  unfold Paired at *
  exact Submodule.smul_mem _ c ho

theorem paired_exists {O : Space J →ₗ[J] J} (ho : O ∈ outside H) :
    ∃ z, Paired M u φ O z := by
  induction ho using Submodule.span_induction with
  | mem O ho =>
    obtain ⟨w,hw,rfl⟩ := ho
    exact ⟨_,paired_word M u φ w hw⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨z,hz⟩ := hf
    obtain ⟨w,hw⟩ := hg
    exact ⟨_,paired_add M u φ hz hw⟩
  | smul c f _ hf =>
    obtain ⟨z,hz⟩ := hf
    exact ⟨_,paired_smul M u φ c hz⟩

omit [Fintype κ] in
include hp hl hd in
theorem Paired.component {O : Space J →ₗ[J] J} {z : I₃ → J}
    (ho : Paired M u φ O z) {x : Space J} (hx : x ∈ inside J) :
    Pole.Component p₀ (fun n => (F.ratio.val^3)^n • O ((radial J F.ratio^n) x))
      (fun n => z ⬝ᵥ wave M u φ F.ratio p₀ l n x) := by
  unfold Paired at ho
  refine Submodule.span_induction (p := fun v _ =>
      Pole.Component p₀ (fun n => (F.ratio.val^3)^n • v.1 ((radial J F.ratio^n) x))
        (fun n => v.2 ⬝ᵥ wave M u φ F.ratio p₀ l n x)) ?_ ?_ ?_ ?_ ho
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := hy
    exact inside_component M u φ hp hl hd hx w hw
  · simp only [Prod.fst_zero,Prod.snd_zero,LinearMap.zero_apply,smul_zero,zero_dotProduct]
    exact Pole.Component.zero p₀
  · intro f g _ _ hf hg
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,smul_add,add_dotProduct]
    exact hf.add hg
  · intro c f _ hf
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,smul_dotProduct,smul_comm (_ : ℝ) c]
    exact hf.map (LinearMap.mulLeft ℝ c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
