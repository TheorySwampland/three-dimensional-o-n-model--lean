module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Palette
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Placement

/-! One pair of fixed compact templates at the origin determines
all the microscopic instruments with the same sine parameter and price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

variable {R : Spacing} [DecidableEq I]
open Planar.Recovery.Strong.Magnetic (Window)

abbrev Sample (R : Spacing) := Window (probeBall R)

def raw (R : Spacing) (f : Sample R) := f.val

structure Recipe (I : Type) [Fintype I] [DecidableEq I] (Q : FieldLaw 2) (R : Spacing) where
  outer : I → List (Sample R)
  inner : I → List (Sample R)
  ε : ℝ
  pos : 0 < ε
  B : ℝ
  price : 0 < B
  good : matrix Q (fun j => (outer j).map (raw R)) (fun j => (inner j).map (raw R)) ε ∈
    Reference.Observation.region ε B (fun j => (inner j).map (raw R))

namespace Recipe

theorem exists_of_rank (h : IntegrableWords Q) (U V : I → List (Sample R))
    (h₀ : (matrix Q (fun j => (U j).map (raw R)) (fun j => (V j).map (raw R)) 0).det ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Recipe I Q R, c.outer = U ∧ c.inner = V ∧ c.ε < δ := by
  obtain ⟨ε,he,hd,C,hC,hp⟩ := Reference.Observation.template h
    (fun _ : Unit => fun j => (U j).map (raw R)) (fun _ => fun j => (V j).map (raw R))
    (fun _ => h₀) hδ
  exact ⟨⟨U,V,ε,he,C,hC,mem_of_mem_nhds (hp ())⟩,rfl,rfl,hd⟩

variable (c : Recipe I Q R) (s : Resolution) (hc : ConformalLaw Q Δ)

def send (R : Spacing) (s : Resolution) (hc : ConformalLaw Q Δ)
    (m : ℕ) (i : Fin (s.count m)) : Sample R → SpinTest 2 :=
  (s.place m i R hc (f := raw R) (fun j => j.property.1) (fun j => j.property.2)).choose

theorem sends (R : Spacing) (s : Resolution) (hc : ConformalLaw Q Δ)
    (m : ℕ) (i : Fin (s.count m)) :
    Joint Q Δ (raw R) (send R s hc m i) (probeBall R) (s.site m i R) (s.scaleAt m i R) :=
  (s.place m i R hc (f := raw R) (fun j => j.property.1) (fun j => j.property.2)).choose_spec

def realize (hQ : MeasurePreserving mirrorField Q.toMeasure Q.toMeasure) : Template s I Q :=
  palette s hQ (fun m i j => (c.outer j).map (send R s hc m i))
    (fun m i j => (c.inner j).map (send R s hc m i))
    (by
      intro m i _ a u hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      exact ⟨(sends R s hc m i).compact j,s.place_support m i R (sends R s hc m i)
        (fun k => k.property.2) j⟩)
    c.pos c.price.le
    (fun m i _ => ((sends R s hc m i).expense_eq c.outer c.inner c.ε c.B).mpr c.good)

end Recipe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
