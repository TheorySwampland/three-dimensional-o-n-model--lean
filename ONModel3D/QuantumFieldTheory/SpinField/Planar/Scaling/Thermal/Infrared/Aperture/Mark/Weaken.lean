module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior

/-! The finite residual state and its comparison with the full law
are always taken at the same row temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation
open Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open Thermal.Length
open Bridge.Chain.Adaptive (retract_map)
open scoped ENNReal

variable (τ : Length.Band) {Λ : Finset Site} {q r : ↥Λ → ℝ}
    {x y z w t : Site} {X Y : List Site}
local notation "G" => freeGraph (Newton.Contact.nonneg τ) Λ
local notation "ν" => XY.freeState τ

def state (q : ↥Λ → ℝ) (h0 : (0:Site) ∈ Λ) := Relative.Weak.State.ofGraph G q (retract h0)

theorem strong (hq : q ≤ 1)
    (p : XY.Charge ↥Λ) : XY.fourier (G).charge ((G).weaken q) p ≤
      Dipole.corr ν (relabel Subtype.val p) := by
  refine le_trans ?_ (Length.Return.free_charge (in_band τ.property).1.le p)
  rw [← (G).weaken_one,XY.fourier_eq,XY.fourier_eq]
  exact XY.comparison _ ((G).weaken_nonneg q) ((G).weaken_mono hq) _ _ _

theorem pair_full (hq : q ≤ 1)
    (h0 : (0:Site) ∈ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    (state τ q h0).pair x y ≤ twoPoint ν (x-y) := by
  unfold state State.pair Relative.Weak.State.ofGraph
  refine (strong τ hq _).trans_eq ?_
  rw [map_div,relabel_evaluation,relabel_evaluation,map_div,relabel_evaluation,relabel_evaluation,
    retract_val h0 hx,retract_val h0 hy,(Length.Return.Active.band τ).corr_dipole]

theorem visit_full (hq : q ≤ 1)
    (h0 : (0:Site) ∈ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ) :
    (state τ q h0).visit x y z ≤ fourPoint ν x x y z := by
  unfold state State.visit Relative.Weak.State.ofGraph
  refine (strong τ hq _).trans_eq ?_
  simp only [map_div,map_mul,relabel_evaluation,retract_val h0 hx,
    retract_val h0 hy,retract_val h0 hz,sq]
  rfl

theorem read_source_le (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    (hs : ∀ z ∈ X++Y, z ∈ Λ) (hw : w ∈ Λ) (ht : t ∈ Λ) :
    (state τ r h0).read (Relative.Weak.source X Y w t) ≤ Dipole.corr ν (Relative.Weak.source X Y w t) := by
  have hm (L : List Site) (hl : L ⊆ X++Y) : (L.map (retract h0)).map Subtype.val = L := by
    rw [List.map_map]
    refine List.map_congr_left ?_ |>.trans (List.map_id L)
    exact fun x hx => retract_val h0 (hs x (hl hx))
  unfold state Relative.Weak.State.ofGraph
  refine (strong τ hr _).trans_eq ?_
  simp only [Relative.Weak.source,map_mul,map_div,map_pow,relabel_evaluation,relabel_labels,
    hm X (fun _ hz => List.mem_append_left _ hz),hm Y (fun _ hz => List.mem_append_right _ hz),
    retract_val h0 hw,retract_val h0 ht]

theorem read_word (h0 : (0:Site) ∈ Λ) (X Y : List ↥Λ) (u t : ↥Λ) :
    (state τ r h0).read (Relative.Weak.source (X.map Subtype.val) (Y.map Subtype.val) u.val t.val) =
      XY.fourier (G).charge ((G).weaken r)
        ((labels X / labels Y)^2 / (evaluation u * evaluation t)) := by
  have hu : retract h0 u.val = u := Subtype.ext (retract_val h0 u.property)
  have ht : retract h0 t.val = t := Subtype.ext (retract_val h0 t.property)
  simp only [state,Relative.Weak.State.ofGraph,Relative.Weak.source,map_div,map_mul,map_pow,relabel_evaluation,
    relabel_labels,retract_map h0,hu,ht]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
