module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Column
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! To pair a cubic transfer with an ordinary exterior word, restore each magnetic leg unit before taking the critical component. -/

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

open Network.Flow.Mark (view_radial)
open Free (functional_word value join_location)

theorem spin_step (w : Family) (i : Fin w.1) :
    Advances a M (a.eval M u.ratio) (tags W w i) :=
  Spin.advances a M u.spectrum u.seed u.prepared.available (u.prepared.lower.trans u.prepared.upper)
    _ _ (u.prepared.step M _)

theorem column_transfer (w : Family) (hw : Interior w) (k : ℕ) (i : I₃) :
    (transfer M u φ ^ k *ᵥ column M u φ (word J w)) i =
      φ (factor M u w * (γ^k • coefficient a M u.spectrum (tags W w)
        (a.eval M u.ratio) (locations w) k i)) := by
  let y : I₃ → B := fun j => outputKernel a M u.spectrum j (tags W w) (region (locations w))
  let T₀ := step a M u.spectrum 3
  have he : column M u φ (word J w) = φ (factor M u w) • (φ ∘ y) := by
    funext j
    rw [column_word,entryOf,map_mul]
    rfl
  have ht : transfer M u φ ^ k = φ.toRingHom.mapMatrix (T₀^k) := (map_pow φ.toRingHom.mapMatrix T₀ k).symm
  have hc := congrFun (multiple u.spectrum u.prepared.available (spin_step M u w)
    (x := locations w) hw.2 k) i
  rw [he,ht,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,hc,map_mul]
  exact congrArg (_ * ·) (φ.toRingHom.map_mulVec (T₀^k) y i).symm

theorem block_pair (w : Family) (hw : Interior w) (O : Family) (k : ℕ) :
    row M u φ O ⬝ᵥ (transfer M u φ ^ k *ᵥ column M u φ (word J w)) =
    φ ((factor M u O * factor M u w) *
      (γ^k • block a M u.spectrum (tags W w) (tags W O) (a.eval M u.ratio) 3
        (locations w) (locations O) k)) := by
  rw [dotProduct,block,Finset.smul_sum,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [row,column_transfer M u φ w hw,← map_mul,← smul_mul_assoc]
  congr 1
  ring

theorem ordinary (w : Family) (hw : Interior w) (O : Family) (ho : Exterior O) :
    ∀ᶠ k in atTop, view H O ((radial J (radix m)^k) (word J w)) =
      φ ((factor M u O * factor M u w) * (((a.eval M u.ratio)^w.1)^k *
        direct a M (tags W w) (tags W O) (smaller m k (locations w)) (locations O))) := by
  have hb := Smooth.base_one v
  have hy : Function.Injective (origin (locations O)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  have hχ (n : ℕ) (x : ℝ) (hx : 0 < x) : χ ((b⁻¹)^n*x) = a.eval M u.ratio ^ n * χ x := by
    rw [u.charge_mul M _ (pow_pos (inv_pos.mpr (one_pos.trans hb)) _) x hx,
      u.charge_pow M _ (inv_pos.mpr (one_pos.trans hb)),u.charge_radix]
  filter_upwards [apart hb (x := locations w) hw.2 hy] with k hk
  have hi : Function.Injective (locations (join O (shrinkBy (lens (radix m) k) w))) := by
    rw [join_location,locations_smaller]
    obtain ⟨hi,hj,hij⟩ := Fin.append_injective_iff.mp hk
    exact Fin.append_injective_iff.mpr ⟨hj,hi,fun i j => (hij j i).symm⟩
  rw [view_radial,Fields.read,functional_word,Free.value,ite_eq_left hi,
    moment_smaller a M W χ hχ,← map_pow,← map_mul]
  rw [show (join O (shrinkBy (lens (radix m) k) w)).1 = O.1 + w.1 from rfl,pow_add]
  unfold factor
  congr 1
  ring

theorem word_component (w : Family) (hw : Interior w) (O : Family) (ho : Exterior O)
    {l : ℕ} (hl : 0 < l) : Pole.Component 1
      (fun n => γ^(l*n) • view H O ((radial J (radix m)^(l*n)) (word J w)))
      (fun n => row M u φ O ⬝ᵥ (transfer M u φ ^ (l*n) *ᵥ column M u φ (word J w))) := by
  have hy : Function.Injective (origin (locations O)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  have ht : ρ (a.eval M u.ratio) = b^(-Δ) := (Pair.residue_eval _ _ _).trans u.prepared.base
  have hh := component u.spectrum u.prepared.available (spin_step M u w)
    (x := locations w) hw.2 (tags W O) hy hl ht u.positive
  simp only [block_pair M u φ w hw O]
  refine (hh.map (φ.toLinearMap.comp (LinearMap.mulLeft ℝ
    (factor M u O * factor M u w)))).congr ?_
  filter_upwards [(along hl).eventually (ordinary M u φ w hw O ho)] with n hn
  rw [hn,LinearMap.comp_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,
    mul_smul_comm,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
