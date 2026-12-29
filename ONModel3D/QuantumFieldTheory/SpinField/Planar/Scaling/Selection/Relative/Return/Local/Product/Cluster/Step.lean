module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement.Threshold
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Window

/-! Peel the distant labels one after another while a whole cluster stays
together. Each input of the cluster keeps its own center, so the decay in the
outer distance is not weakened by the size of the cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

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

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open LocalTest (blend_assoc blend_comm blend_unit)
open Band.Path (reportDivisor reportIndex report_gap)
open Meet.Reading

private theorem grouped_append (s : Setup v r) {I : Type*} (J H : List I) (g : I → Test)
    (x : I → Site) :
    groupedSeries s (J++H) g x = blend (groupedSeries s J g x) (groupedSeries s H g x) := by
  induction J with
  | nil =>
    change _ = blend (embed (Meet.Restart.Layer.unitTest v.estimates)) _
    rw [blend_comm,List.nil_append]
    exact (blend_unit _ v.estimates).symm
  | cons i J ih => rw [List.cons_append,groupedSeries_cons,ih,groupedSeries_cons,blend_assoc]

private theorem grouped_map (s : Setup v r) {I H : Type*} (J : List I) (t : I → H) (g : H → Test)
    (x : H → Site) :
    groupedSeries s (J.map t) g x = groupedSeries s J (g ∘ t) (x ∘ t) := by
  rw [groupedSeries,groupedSeries,List.map_map]
  rfl

variable {p q : ℕ}

/-- The error of separating every distant label from the unsplit cluster. -/
def clusterError (s : Setup v r) (H : List (Fin p)) (f : Fin p → Test) (y : Fin p → Site)
    (c : Test) (u : Site) : Test :=
  posterior s (blend (groupedSeries s H f (fun i => width m • y i)) (linear (S (width m • u)) c)) -
    blend (groupedSeries s H (fun i => posterior s (f i)) y) (linear (S u) (posterior s c))

/-- The list of the remaining labels together with the inputs of the cluster. -/
def rest (H : List (Fin p)) : List (Fin p ⊕ Fin q) :=
  H.map Sum.inl ++ (indices q).map Sum.inr

def restSite (y : Fin p → Site) (u : Site) (w : Fin q → Site) (i : Fin p) :
    Fin p ⊕ Fin q → Site :=
  Sum.elim (fun j => width m • (y j-y i)) (fun j => width m • (u-y i)+w j)

private theorem rest_series (H : List (Fin p)) (f : Fin p → Test) (y : Fin p → Site) (u : Site)
    (h : Fin q → Test) (w : Fin q → Site) (i : Fin p) :
    groupedSeries s (rest H) (Sum.elim f h) (restSite (m := m) y u w i) =
      blend (groupedSeries s H f (fun j => width m • (y j-y i)))
        (linear (S (width m • (u-y i))) (groupedSeries s (indices q) h w)) := by
  rw [rest,grouped_append,grouped_map,grouped_map,groupedSeries_shift]
  rfl

theorem clusterError_nil (f : Fin p → Test) (y : Fin p → Site) (c : Test) (u : Site) :
    clusterError s [] f y c u = 0 := by
  have hu (x : Test) : blend (embed (Meet.Restart.Layer.unitTest v.estimates)) x = x := by
    rw [blend_comm]
    exact blend_unit x v.estimates
  change posterior s (blend (embed (Meet.Restart.Layer.unitTest v.estimates)) _) -
    blend (embed (Meet.Restart.Layer.unitTest v.estimates)) _ = 0
  rw [hu,hu]
  exact sub_eq_zero.mpr (posterior_translate_series s u c)

theorem clusterError_cons (i : Fin p) (H : List (Fin p)) (f : Fin p → Test) (y : Fin p → Site)
    (u : Site) (h : Fin q → Test) (w : Fin q → Site) :
    clusterError s (i::H) f y (groupedSeries s (indices q) h w) u =
      linear (S (y i)) (splitError s (rest H) (f i) (Sum.elim f h) (restSite (m := m) y u w i)) +
        blend (linear (S (y i)) (posterior s (f i)))
          (clusterError s H f y (groupedSeries s (indices q) h w) u) := by
  let c := groupedSeries s (indices q) h w
  let X := blend (groupedSeries s H f (fun j => width m • y j)) (linear (S (width m • u)) c)
  have hpos (z : Site) : width m • y i + width m • (z-y i) = width m • z := by
    rw [← smul_add,add_comm (y i),sub_add_cancel]
  have hX : linear (S (width m • y i)) (groupedSeries s (rest H) (Sum.elim f h)
      (restSite (m := m) y u w i)) = X := by
    rw [rest_series,Pair.shift_blend,groupedSeries_shift,shift_add_apply]
    simp only [hpos,X,c]
  have ht (F : Test) : posterior s (linear (S (width m • y i)) F) = linear (S (y i)) (posterior s F) :=
    posterior_translate_series s (y i) F
  rw [splitError,map_sub,Pair.shift_blend,← ht,← ht,← ht,Pair.shift_blend,hX,
    clusterError,clusterError,groupedSeries_cons,groupedSeries_cons,blend_assoc,blend_assoc,
    ← Pair.multiplySeries_apply _ (_ - _),map_sub,Pair.multiplySeries_apply,Pair.multiplySeries_apply]
  simp only [← ht,X,c]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
