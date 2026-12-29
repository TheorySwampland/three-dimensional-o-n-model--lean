module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece

/-! The first coordinates on finite words determine the entire
linear response whenever it obeys a regular layer bound. In
particular they determine the integrated self-covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open LocalTest Insertion Insertion.Variation
open Meet.Restart.Layer (shiftMap average)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

open Module Reference.Action Reference.Action.Series MvPowerSeries
open Meet.Restart.Layer (unitTest)

theorem zero_of_words {D : Dual ℝ (regular hk)} (hc : Controlled D)
    (e : Estimates hk) (hw : ∀ z : Pattern A,
      D ((label (hk := hk)).mark z.1 z.2 (unitTest e)) = 0) : D = 0 := by
  apply LinearMap.ext
  intro f
  change D f = 0
  have hu := (piece_absolute f).killed hc
  rw [piece_sum] at hu
  apply hu
  intro n
  let S := cubes.box n
  obtain ⟨a,ha⟩ := (source hk).slice_expand cubes n f.val
  have hp : piece f n = ∑ x, a x • (label (hk := hk)).mark S x (unitTest e) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [unitTest,label_one e,Submodule.coe_smul_of_tower]
    exact ha
  rw [hp,map_sum]
  exact Finset.sum_eq_zero fun x _ => by rw [map_smul,hw ⟨S,x⟩,smul_zero]

variable [Fintype ι] {Q : Series ι (Dual ℝ (regular hk))} {u : ι → ℝ}

theorem zero_of_coefficients (hc : Controlled (Center.differential Q u))
    (e : Estimates hk)
    (hz : ∀ z, ∑ j, u j * coeff (Finsupp.single j 1) (Center.Test.words e Q z) = 0) :
    Center.differential Q u = 0 := by
  apply zero_of_words hc e
  intro z
  rw [Center.differential_apply]
  simpa only [Center.Test.words,Center.reading,value_embed] using hz z

theorem Reads.zero (hh : Homogeneous q) {g : regular hk} {D : Dual ℝ (regular hk)}
    (hD : Reads hh g D) (hc : Controlled D)
    (hQ : Center.differential Q u = D) (e : Estimates hk)
    (hz : ∀ z, ∑ j, u j * coeff (Finsupp.single j 1) (Center.Test.words e Q z) = 0) :
    HasSum (fun i => ⟪g.val,(shiftMap hk hh i g).val⟫) 0 := by
  have he : D = 0 := hQ.symm.trans (zero_of_coefficients (hQ.symm ▸ hc) e hz)
  have hs := hD g
  rw [he] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end
