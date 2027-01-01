module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Word


/-! The ordinary and clipped energy density are independent of the ordering of all magnetic legs. This permits the distinguished child to occupy the first available graph slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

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
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

open Insertion MeasureTheory
open Critical (Spacing)
open Smooth (positions)
open QFTInfra.Foundation (radius)



set_option maxHeartbeats 900000

theorem source_reindex (x : Cloud q) (k : Fin q → Fin 2) (σ : Equiv.Perm (Fin q))
    (y : Vector) :
    source p w U.spectrum U.seed ψ u (Short.region (x ∘ σ)) (k ∘ σ) y =
      source p w U.spectrum U.seed ψ u (Short.region x) k y := by
  rw [source_read,source_read]
  refine Finset.sum_congr rfl fun j _ => congrArg (u j * ·) ?_
  let P := label U.spectrum U.seed ∘ k
  change Pair.jetRead a M (lower a M ψ) (Smooth.kernel a M
    (Fin.cons (Smooth.neutral p w j) (P ∘ σ) : Fin (q+1) → Label s)
    (Short.region (Fin.cons y (x ∘ σ)))) = _
  rw [cons,cons,Short.kernel_reindex]
  rfl

theorem exchange {I O : Family} (h : Reorders I O) (y : Vector) :
    density p w U ψ u I y = density p w U ψ u O y := by
  obtain ⟨j,I⟩ := I
  obtain ⟨l,O⟩ := O
  have he : j = l := h.size
  subst l
  obtain ⟨σ,hσ⟩ := h
  let P : Family := ⟨j,I⟩
  let T : Family := ⟨j,O⟩
  have hx : locations P = locations T ∘ σ := funext fun i =>
    congrArg Network.Flow.Item.center (hσ i)
  have hk : colorAt P = colorAt T ∘ σ := funext fun i =>
    congrArg (fun t : Network.Flow.Item => t.pin.2.2) (hσ i)
  have hf : Short.Cubic.factor M U P = Short.Cubic.factor M U T := by
    refine congrArg (U.norm M ^ j * ·) (Fintype.prod_equiv σ _ _ fun i => ?_)
    exact congrArg (fun t : Network.Flow.Item => U.charge M t.first) (hσ i)
  change density p w U ψ u P y = density p w U ψ u T y
  rw [density,density,Function.comp_apply,Function.comp_apply,hf,hx,hk,source_reindex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
