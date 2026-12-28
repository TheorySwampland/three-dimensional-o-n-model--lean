module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Projection

/-! A common preprojection core can be used for all charges.
At each fixed width only a zero-time representation of one operator
is requested. Its two unit-time identities determine the radial
expansions and every lattice reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model

open Filter Function
open Selection.Threshold (Fiber)
open Mixing (RegularHeat Order)
open Delete.Exterior (Motion System)
open Cross.Ratio (frame)
open ContinuousLinearMap (adjoint)
open Disk (Lattice origin)
open Disk.Cone (Realizes)
open Signed (Data)

variable {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P (u : Filter ι)} {G : Motion P}
  {χ ψ : P.Charge} {b : ℝ} {J : ℕ} {Ω v : P.E}
  {R : Requirement P (u : Filter ι) N} {hn : Tendsto N (u : Filter ι) atTop}

/-- The lattice column is expressed in coordinates of the unit
disk, so the physical operator and the vacuum do not vary with width. -/
def Column (A : Frame P (u : Filter ι)) (G : Motion P) (Ω : P.E) (χ : P.Charge)
    (R : Requirement P (u : Filter ι) N) (hn : Tendsto N (u : Filter ι) atTop)
    (X : P.E →L[ℝ] P.E) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∃ t : Lattice u N (Axial.width j) P χ,
    t.frame = frame A G (Axial.width j) ∧
    Realizes t.frame (fun _ => origin) Ω ∧ t.action = X ∧
    R j (t.table hn (Axial.width_pos j)).board (G.terminal 1)

def Admissible (A : Frame P (u : Filter ι)) (G : Motion P) (Ω : P.E) (χ : P.Charge)
    (R : Requirement P (u : Filter ι) N) (hn : Tendsto N (u : Filter ι) atTop)
    (v : P.E) : Prop :=
  ∃ X : P.E →L[ℝ] P.E, Column A G Ω χ R hn X ∧
    G.H (adjoint X Ω) = G.terminal 1 (P.project χ v) ∧
    G.H (X Ω) = G.terminal 1 (G.J (P.project χ v))

theorem Admissible.data (ha : Admissible A G Ω χ R hn v) (h : System A G N J b)
    (hh : RegularHeat P) (ho : Order P χ) (hc : G.Charge χ ψ)
    (hu : terminal χ (G.terminal 1) = P.ground χ) :
    ∃ Z : Data (frame A G) χ ψ R, Z.x.state 0 = P.project χ v := by
  obtain ⟨X,ht,h₁,h₂⟩ := ha
  obtain ⟨x,hx⟩ := hh.resolve (P.project χ v)
  obtain ⟨y,hy⟩ := hh.resolve (G.J (P.project χ v))
  have hb := Ratio.contract h hn
  have hd := Ratio.doubles h hn
  refine ⟨⟨x,y,G.terminal 1,G.terminal 1,by rw [hx,project ho],
    by rw [hy,exchange ho hc],hu,hb,hb,hd,hd,?_⟩,hx⟩
  filter_upwards [ht] with j hj
  obtain ⟨t,hA,hΩ,hX,hR⟩ := hj
  have hl := legs (x := x) (y := y) h hn hh (Axial.width_pos j) t hA hΩ
    (by rwa [hX,hx]) (by rwa [hX,hy])
  exact ⟨t.table hn (Axial.width_pos j),hl.1,hl.2,hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model
end
