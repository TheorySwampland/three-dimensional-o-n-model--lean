module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Poisson

/-! A whole real direction can be tested at once. If its linear
potential is fixed by the block sum, any convergent translate
reading is the differential of the normalized signed law. -/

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

open Meet.Restart.Layer (unitTest shift_mean advance)
open Module Reference.Action MvPowerSeries
variable [Fintype ι]

def direction (h : Row ι hk) (u : ι → ℝ) : regular hk :=
  ∑ i, u i • h (Finsupp.single i 1)

theorem combined (he : Screen e) (hh : Homogeneous q) {h : Row ι hk} {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T) (u : ι → ℝ) (f : regular hk) :
    HasSum (fun i : Site =>
      ⟪f.val,(shiftMap hk hh i (direction h u)).val⟫ -
        ⟪(reverse e f).val,(reverse e (shiftMap hk hh i (direction h u))).val⟫)
      (∑ j, u j * average hk (T (Finsupp.single j 1) f)) := by
  refine (hasSum_sum (s := Finset.univ) fun j _ =>
    (response he hh hT (d := Finsupp.single j 1) (Finsupp.degree_single _ _) f).mul_left
      (u j)).congr_fun ?_
  intro i
  simp only [direction,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    inner_sum,real_inner_smul_right,mul_sub,Finset.sum_sub_distrib]

theorem Reads.constant (hh : Homogeneous q) {g : regular hk} {D : Dual ℝ (regular hk)}
    (hD : Reads hh g D) (hg : average hk g = 0) (e : Estimates hk) :
    D (unitTest e) = 0 := by
  apply (hD _).unique
  have hz (i : Site) : ⟪(unitTest e).val,(shiftMap hk hh i g).val⟫ = 0 :=
    (shift_mean hk hh i g).trans hg
  simp only [hz]
  exact hasSum_zero

theorem Reads.identify (he : Screen e) (hh : Homogeneous q)
    {F : ι → MvPowerSeries ι ℝ} {Q : Series ι (Dual ℝ (regular hk))}
    {h : Row ι hk} {h₀ : h 0 = 0} (hT : Approaches (finiteWeights e h h₀) cubes.box T)
    (hQ : Center.Law F T (average hk) (unitTest e) Q)
    (hz : ∀ j, constantCoeff (F j) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    {u : ι → ℝ} (ha : advance hh e (direction h u) = direction h u)
    (hg : average hk (direction h u) = 0)
    {D : Dual ℝ (regular hk)} (hD : Reads hh (direction h u) D) :
    Center.differential Q u = D := by
  refine hQ.identify hz hd u D (fun f => ⟨Center.Test.green e f,?_⟩)
    (hD.constant hh hg e) (fun f => ?_)
  · rw [hT.start,Center.Test.commute]
    exact (Center.Test.poisson e).inverse f
  have hs := (hD f).sub (combined he hh hT u f)
  simp only [sub_sub_cancel] at hs
  rw [hT.start,← (grouped hh ha (reverse e f) hs).unique (hD _),sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end
