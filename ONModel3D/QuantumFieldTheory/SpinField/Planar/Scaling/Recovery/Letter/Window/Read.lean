module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Recode

/-! A single finite letter table for all locations. The table
is applied to a vector measured inside the tile. Private choices of
height and Gaussian noise yield the joint local experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
local notation "Ω" => SpinConfiguration 2

structure Window (U : Type) [MeasurableSpace U] (c : Site) (L : ℕ) where
  read : Site → Ω → U
  measurable : ∀ i, Measurable (read i)
  support : ∀ i, DependsOn (read i) (Block.tile c L i : Set Site)

namespace Window

variable {U E H I : Type} [MeasurableSpace U] [MeasurableSpace E]
    [MeasurableSpace H] {c : Site} {L : ℕ}
    (X : Window U c L) {F : U → E → I × Fin 2 → ℝ}
    (hF : Measurable (Function.uncurry F))

def localRead (v : Site) (σ : Ω) (b : Near) := X.read (v + b.val) σ

theorem measurable_localRead (v : Site) : Measurable (X.localRead v) :=
  Measurable.of_eval fun b => X.measurable (v + b.val)

def panel (F : U → E → I × Fin 2 → ℝ) (v : Site)
    (e : Near → E) (i : (Near × I) × Fin 2) (σ : Ω) :=
  F (X.localRead v σ i.1.1) (e i.1.1) (i.1.2,i.2)

include hF in
theorem panel_measurable (v : Site) (e : Near → E) (i : (Near × I) × Fin 2) :
    Measurable (X.panel F v e i) :=
  (measurable_pi_apply (i.1.2,i.2)).comp
    (hF.comp ((X.measurable _).prodMk measurable_const))

include hF in
theorem panel_joint (v : Site) (i : (Near × I) × Fin 2) :
    Measurable (fun p : (Near → E) × Ω => X.panel F v p.1 i p.2) :=
  (measurable_pi_apply (i.1.2,i.2)).comp (hF.comp
    (((X.measurable _).comp measurable_snd).prodMk
      ((measurable_pi_apply _).comp measurable_fst)))

omit [MeasurableSpace E] in
theorem panel_local (F : U → E → I × Fin 2 → ℝ) (v : Site) (e : Near → E)
    (i : (Near × I) × Fin 2) : Block.Local L (X.panel F v e i) := by
  let j := v + i.1.1.val
  refine ⟨(Block.tile c L j : Set Site),fun σ τ h => ?_,fun x hx y hy => ?_⟩
  · exact congrArg (fun u => F u (e i.1.1) (i.1.2,i.2)) (X.support j h)
  change x ∈ Block.tile c L j at hx
  change y ∈ Block.tile c L j at hy
  rw [← dist_eq_norm,Block.width]
  push_cast
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (Block.tile_dist hx) (Block.tile_dist hy)).trans (by linarith))

variable [Fintype I] [DecidableEq I] [Fintype H] [MeasurableSingletonClass H]
    {π : Measure E} [IsProbabilityMeasure π] (P : Plan H π)

def sensor (hF : Measurable (Function.uncurry F)) : Sensor (P.Alphabet (I × Fin 2)) c L where
  read σ i := (P.partition (I × Fin 2)).law (F := F (X.read i σ))
    (hF.comp measurable_prodMk_left)
  measurable i w := ((P.partition (I × Fin 2)).mass_measurable hF w).comp (X.measurable i)
  support i w := by
    intro σ τ h
    exact congrArg (fun u => (P.partition (I × Fin 2)).mass (F u) w) (X.support i h)

theorem sensor_mass (i : Site) (σ : Ω) (w : P.Alphabet (I × Fin 2)) :
    ((X.sensor P hF).read σ i).mass w =
      (P.partition (I × Fin 2)).mass (F (X.read i σ)) w := rfl

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
end
