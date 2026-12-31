module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Value
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For an ordinary magnetic word all slot corrections equal one scalar times the kernel. The scalar is common to every configuration and color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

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
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Ward (regulated approximation logRadius)
variable (r n)

def color (k : Fin 2) := spin r n (Pi.single k 1)

variable {r n}

theorem project_color (k : Fin 2) : Mixed.project r n (color r (n+1) k) = color r n k := by
  funext i
  change Jet.project n (color r (n+1) k i) = _
  cases i with
  | inl j => exact map_zero _
  | inr j =>
    change Jet.project n ((Pi.single k 1 : Fin 2 → Jet ℂ (n+1)) j) = (Pi.single k 1 : Fin 2 → Jet ℂ n) j
    simp [Pi.single_apply]

theorem dot_color (k : Fin 2) : dot r n (color r (n+1) k) = 0 := by
  have ho : Jet.dot (F := ℂ) n 1 = 0 := by
    have h := Jet.dot_mul (F := ℂ) (n := n) 1 1
    simpa only [one_mul,map_one,mul_one,left_eq_add] using h
  funext i
  change Jet.dot n (color r (n+1) k i) = 0
  cases i with
  | inl j => exact map_zero _
  | inr j =>
    change Jet.dot n ((Pi.single k 1 : Fin 2 → Jet ℂ (n+1)) j) = 0
    rw [Pi.single_apply]
    split <;> simp [ho]

theorem connection_color (γ : Fin r → Fin r → Jet ℂ n) (δ : Jet ℂ n) (k : Fin 2) :
    connection (block γ δ) (color r (n+1) k) =
      spin r n (scalarAction δ (Pi.single k 1)) := by
  rw [connection,_root_.add_apply,ContinuousLinearMap.comp_apply,dot_color,
    zero_add,project_color,block_matrix,color,both_spin]

variable (W : (Fin r ⊕ Fin 2) → Label s)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (x : Region q) (k : Fin q → Fin 2)

def integral (ε : ℝ) : Jet ℂ n :=
  regulated radialCut ε (incoming a M W (lower a M ψ) q) (pad r n u)
    x (fun i => color r n (k i))

theorem term (γ : Fin r → Fin r → Jet ℂ n) (δ : Jet ℂ n)
    (E : ℝ → (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n) (J : ℝ → Jet ℂ n) (d : ℕ) :
    Ward.approximation radialCut b⁻¹ (Mixed.project r n) (connection (block γ δ))
      (fun t => both (E t) (scalarAction (J t))) (mixed a M W (lower a M ψ) q)
      (incoming a M W (lower a M ψ) q) (pad r n u) d x (fun i => color r (n+1) (k i)) =
    integral W ψ u x k (b⁻¹^d) + q • ((J (logRadius b⁻¹ d) + δ) *
      mixed a M W (lower a M ψ) q x (fun i => color r n (k i))) := by
  let c (i : Fin q) := color r n (k i)
  have hs (i : Fin q) (j : Jet ℂ n) := scalar_slot (lower a M ψ) W x c i (Pi.single (k i) 1) j rfl
  have he : Mixed.project r n ∘ (fun i => color r (n+1) (k i)) = c := funext fun _ => project_color _
  have hi : (1 : ((Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ] (Fin r ⊕ Fin 2) → Jet ℂ n) ∘ c = c := rfl
  have hb := inv_pos.mpr (one_pos.trans (Smooth.base_one v))
  rw [Ward.approximation,Ward.response,Ward.corrected,Ward.response,Ward.exp_logRadius hb,he,hi]
  have hu (i : Fin q) (t : ℝ) :
      both (E t) (scalarAction (J t)) (c i) =
        spin r n (scalarAction (J t) (Pi.single (k i) 1)) := both_spin ..
  simp only [Ward.insert,connection_color,he,hi,hu,hs,sum_const,card_univ,Fintype.card_fin]
  rw [add_mul,smul_add,← add_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
