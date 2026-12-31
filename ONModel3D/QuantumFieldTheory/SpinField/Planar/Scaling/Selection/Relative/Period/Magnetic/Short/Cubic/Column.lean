module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Symmetry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Every ordinary word determines a cubic column, independent of the chosen enumeration of its marked legs. -/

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

private theorem reindex (i : I₃) (P : Fin q → Label s) (x : Cloud q) (σ : Equiv.Perm (Fin q)) :
    outputKernel a M u.spectrum i (P ∘ σ) (region (x ∘ σ)) =
      outputKernel a M u.spectrum i P (region x) := by
  have he (n : ℕ) (z : Mesh q) :
      Smooth.localProduct s (batch (P ∘ σ) n) (Smooth.permute σ z) =
      Smooth.localProduct s (batch P n) z := by
    change Product.groupedSeries s (indices q) (batch P n ∘ σ) (sites z ∘ σ) = _
    rw [← Smooth.grouped_reindex,Smooth.grouped_perm (Smooth.indices_perm σ)]
    rfl
  have hl (L : Dual ℝ B) : Smooth.Grid.limit (width m)
      (fun n z => L (output a M u.spectrum i (P ∘ σ) n z)) [] (region (x ∘ σ)) =
      Smooth.Grid.limit (width m) (fun n z => L (output a M u.spectrum i P n z)) [] (region x) := by
    unfold Smooth.Grid.limit
    apply congrArg (limUnder atTop)
    funext n
    simp only [Smooth.Grid.sample,Smooth.Grid.normalized,Smooth.Grid.strideDiff,
      List.length_nil,pow_zero,one_smul]
    change L (output a M u.spectrum i (P ∘ σ) n (Smooth.permute σ (snap m n x))) = _
    rw [output,he]
    rfl
  simp only [outputKernel,Smooth.assemble,hl]

def factor (w : Family) : B := u.norm M ^ w.1 * units χ w

def entryOf (i : I₃) (w : Family) : J :=
  φ (factor M u w * outputKernel a M u.spectrum i (tags W w) (region (locations w)))

private theorem consistent (i : I₃) : (entryOf M u φ i).FactorsThrough pins := by
  rintro ⟨n,f⟩ ⟨l,w⟩ h
  have he : n = l := (Free.pins_size ⟨n,f⟩).symm.trans ((congrArg Multiset.card h).trans (Free.pins_size ⟨l,w⟩))
  subst l
  obtain ⟨σ,hσ⟩ := Free.order (fun i => (f i).pin) (fun i => (w i).pin) h
  have hx : locations ⟨n,f⟩ = locations ⟨n,w⟩ ∘ σ := by
    funext i
    exact (Free.center _).trans ((congrArg Prod.fst (hσ i)).trans (Free.center _).symm)
  have ht : tags W ⟨n,f⟩ = tags W ⟨n,w⟩ ∘ σ := by
    funext i
    exact congrArg (fun z : Leg => W z.2.2) (hσ i)
  have hu : units χ ⟨n,f⟩ = units χ ⟨n,w⟩ := by
    refine Fintype.prod_equiv σ _ _ (fun i => ?_)
    exact congrArg χ ((Free.first _).trans ((congrArg (fun z : Leg => z.2.1.val) (hσ i)).trans (Free.first _).symm))
  rw [entryOf,entryOf,factor,factor,hu,hx,ht,reindex]

def column : Space J →ₗ[J] (I₃ → J) :=
  LinearMap.pi fun i => Speed.Depth.Radial.Magnetic.Word.Cut.Free.functional
    (Function.extend pins (entryOf M u φ i) 0)

theorem column_word (w : Family) (i : I₃) :
    column M u φ (word J w) i = entryOf M u φ i w := by
  rw [column,LinearMap.pi_apply,Network.Flow.Mark.word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.functional_finset]
  exact (consistent M u φ i).extend_apply _ _

def row (O : Family) (i : I₃) : J :=
  φ (factor M u O * kernel a M (outer u.spectrum (tags W O) 3 i) (region (origin (locations O))))

def transfer := (step a M u.spectrum 3).map φ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
