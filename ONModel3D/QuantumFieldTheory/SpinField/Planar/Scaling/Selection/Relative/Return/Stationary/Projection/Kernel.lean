module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Gradient

/-! The full and one-letter-omitted posterior derivatives vanish
in a direction with zero root gradient. An auxiliary high monomial
records exactly one copy of the direction at each requested degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference MeasureTheory Module
open Reference.LocalTest (regular Predicts predicts_of_close puncture)
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer (gradient shiftMap)

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [DecidableEq ι] {q : Letters A}
    {m : ℕ} {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A}
    {hk : K.push q = q} {e : Estimates hk} {h : Row ι hk}
    {T V : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {v : regular hk}

theorem posterior_derivative_kernel (he : Screen e) (hh : Homogeneous q)
    (h₀ : h 0 = 0) (hT : Predicts (finiteWeights e h h₀) cubes.box T)
    (i : Site) (hV : Predicts (finiteWeights e h h₀) (puncture i) V)
    (hv : gradient hh e 0 v = 0) (j : ι) (d : ι →₀ ℕ) (b : regular hk) :
    HasSum (fun x : Site => (covariance T b (shiftMap hk hh x v) d).val) 0 ∧
      HasSum (fun x : Site => (covariance V b (shiftMap hk hh x v) d).val) 0 := by
  let a := Finsupp.single j (d.degree+1)
  have hd : d.degree < a.degree := by simp [a,Finsupp.degree_single]
  have ha : a ≠ 0 := by
    intro e
    rw [e,map_zero] at hd
    exact (Nat.not_lt_zero _) hd
  let u (k : ι →₀ ℕ) := h k + if k = a then v else 0
  have hu₀ : u 0 = 0 := by simp [u,ne_comm (a := (0 : ι →₀ ℕ)),ha,h₀]
  have hgrad (k : ι →₀ ℕ) : gradient hh e 0 (u k - h k) = 0 := by
    dsimp only [u]
    rw [add_sub_cancel_left]
    split
    · exact hv
    exact map_zero _
  obtain ⟨U,hU,hclose⟩ := he.approaches hh (h := u) hu₀
  have hU' : Predicts (finiteWeights e u hu₀) cubes.box U := predicts_of_close hclose
  have heq := he.gradient_eq hh hgrad hT.approaches hU
  subst U
  obtain ⟨W,hW⟩ := hU'.deleted i
  have heq := hT.deleted_eq hV hU' hW
  subst W
  have hfull := (Variation.derivative he hh hT.approaches hU (fun _ => rfl) hd b).2
  have homit := (derivative_missing he hh hV.approaches hW.approaches (fun _ => rfl) hd b).2
  simpa only [sub_self,Submodule.coe_zero] using And.intro hfull homit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
