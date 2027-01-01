module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Test
import Mathlib.Tactic.Abel

/-! The standard pair shifts the subtraction by precisely the drift; take derivatives on monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response (jetGroup jetSpace jetComplete)
attribute [local instance] jetGroup jetSpace jetComplete
open Filter
open scoped Topology
open Insertion.Tree.Route (Test)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Letter.Period.Magnetic.Short.Free (pins list_pins)
open Flow.Mark.Source (list)
local notation "J" => Jet ℂ n

theorem balanced_limit {a b : ℕ → J} {m x δ d z : J} {k : ℕ}
    (h : Tendsto (fun j => a j - halveBy z (k • b j)) atTop (𝓝 d))
    (hp : Tendsto (fun j => (1/2:ℝ) • b j - j • m) atTop (𝓝 (x+δ))) :
    Tendsto (fun j => a j - k • ((j • m + δ + x) * z)) atTop (𝓝 d) := by
  let L := k • times z
  have ht : Tendsto (fun j => (1/2:ℝ) • b j - j • m - (x+δ)) atTop (𝓝 0) := by
    simpa only [sub_self] using hp.sub_const (x+δ)
  have he := h.add ((L.continuous.tendsto 0).comp ht)
  rw [map_zero,add_zero] at he
  refine he.congr fun j => ?_
  rw [map_nsmul]
  change a j - k • (z * ((1/2:ℝ) • b j)) +
    k • (z * ((1/2:ℝ) • b j - j • m - (x+δ))) = _
  rw [mul_comm _ z,mul_sub,mul_sub,mul_add,mul_add,mul_add,
    smul_sub,smul_sub,smul_add,smul_add,smul_add]
  abel

def derivative (W : Insertion.Tree.Route.Test (n+1)) : Insertion.Tree.Route.Test n :=
  functional fun m => Jet.dot n (W (word _ (list id m)))

theorem derivative_word (W : Insertion.Tree.Route.Test (n+1)) (w : Family) :
    derivative W (word _ w) = Jet.dot n (W (word _ w)) := by
  conv_lhs => rw [derivative,word,functional_finset]
  change Jet.dot n (W (word _ (list id (pins w)))) = _
  rw [list_pins]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
