module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Color.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Scale

/-! The middle half-turn in a column acts on every existing leg.
Twisting the incoming word once more cancels it there and leaves only
the second inserted point rotated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair pair_lt half_twice flip normalized)
open Thermal.Dose.Leg.Insert (site site_radius action action_basis buffer neutral)
open Thermal.Infrared.Replica.Endpoint (field middle column)
open Thermal.Crossing (Spectrum)
open NonGaussian.Pairing (WordBound)

namespace Column

variable {Q : FieldLaw 2} {μ : Spectrum} {i : Fin 3} {k : ℕ} {b : Bool}

def orient (i : Fin 3) (b : Bool) : Point 2 → Point 2 :=
  if b then id else half i

def twist (K : Kernel 2) (Δ : ℝ) (i : Fin 3) (b : Bool) :
    Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  if b then ContinuousLinearMap.id ℝ _ else flip K Δ i

theorem orient_twice (i : Fin 3) (b : Bool) (x : Point 2) :
    orient i b (orient i b x) = x := by
  cases b
  · exact half_twice _ _
  rfl

theorem orient_radius (i : Fin 3) (b : Bool) (x : Point 2) :
    radius (orient i b x) = radius x := by
  cases b
  · exact half_radius _ _
  rfl

theorem orient_smul (i : Fin 3) (b : Bool) (c : ℝ) (x : Point 2) :
    orient i b (c • x) = c • orient i b x := by
  cases b
  · ext j
    simp only [orient,Bool.false_eq_true,ite_false,Thermal.Dose.Leg.half_apply,Pi.smul_apply]
    split <;> simp
  rfl

def move (i : Fin 3) (b : Bool) (a : Word) : Word :=
  let h : Good (orient i b ∘ a.point) := by
    cases b
    · exact a.good.plane (pair_lt i).ne _
    exact a.good
  ⟨a.length,a.label,orient i b ∘ a.point,h.1,h.2.1,h.2.2⟩

theorem twist_basis (g : Geometry K Δ) (i : Fin 3) (b : Bool) (a : Word) :
    twist K Δ i b (basis (magneticExtension K) Δ a) =
      basis (magneticExtension K) Δ (move i b a) := by
  have hm : Buffer.weight Δ (move i b a) = Buffer.weight Δ a := by
    simp only [Buffer.weight,move,Function.comp_apply,mass,orient_radius]
    rfl
  rw [basis,basis,hm,map_smul,vector_eq_state,vector_eq_state]
  cases b
  · rw [twist,ite_eq_right Bool.false_ne_true,Thermal.Dose.Leg.flip,
      turn_state g.conformal (pair_lt i).ne _ _ a.good]
    rfl
  rfl

theorem flow_basis (g : Geometry K Δ) (hs : UnitRadius s) (a : Word) :
    flow (magneticExtension K) Δ s (basis (magneticExtension K) Δ a) =
      basis (magneticExtension K) Δ (reduce hs.1 hs.2 a) := by
  rw [basis_scale,basis,map_smul,flow_vector g.conformal g.bounded hs]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
