module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Progress

/-! Every launch starting in a deletion window admits the required central margin for any shorter cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

variable {S' : Finset (Finset Site)} {y : Site}

variable {b b' : ℂ → Reading} {a i : ℕ} {E : ℝ}

theorem guard_eventually (g : Geometry m H r u δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → ∀ ℓ ≤ N, ∀ l ≥ N, ∀ U : ℕ → Finset Site,
      Interior m l U →
      Guard m H N k (envelope m H k n) U 1 (ℓ/4) ∧
      contains (U 1) (extent m H k n) := by
  filter_upwards [extent_central g k,interior_room g k,eventually_ge_atTop 8]
    with N hN hr hl n hn ℓ hℓ l hU U hu
  obtain ⟨hc,hs⟩ := hr n hn l hU U hu
  exact ⟨⟨⟨hs.large,fun i hi hi' => hs.full i hi (by omega)⟩,by omega,hl,
    fun i hi hi' => ⟨central_contains g hl hU hu hi (by omega),hN n hn i (by omega)⟩⟩,hc⟩

theorem walk_push (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (b : ℂ → Reading)
    (V : Finset (Finset Site)) :
    push (walk m H U j b) V = walk m H U (j+1) (pass m H (labels H U j) b V) := by
  funext L
  rw [push,walk]

theorem walk_order (hb : RegularTable b 0) (i : ℕ) :
    jet (series m H U j M D (walk m H U j b) (n+1)) i =
      ∑ V ∈ active m H (labels H U j) D M i, jet
        (series m H U (j+1) (nextMark m M V) (remainder m H U j M V)
          (walk m H U (j+1) (pass m H (labels H U j) b V)) n) (i-size V) := by
  have hr : Regular m H U j M D (n+1) (walk m H U j b) 0 :=
    fun L _ _ => walk_regular hb L
  rw [hr.jet_eq]
  simp only [walk_push]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
