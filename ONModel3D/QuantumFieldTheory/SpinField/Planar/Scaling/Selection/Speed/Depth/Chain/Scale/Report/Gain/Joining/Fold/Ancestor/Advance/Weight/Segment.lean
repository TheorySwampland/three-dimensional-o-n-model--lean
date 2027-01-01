module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weight.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Weight

/-! One uniform bound for the moving densities and the inverse densities of all their projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Weight

open Real (exp)

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Marginal.Series (scale scale_pos)
open scoped Classical

open Filter Finset MeasureTheory NonGaussian Reference
open WordJet.Refine (project)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Reading (positive)
open Meet.Taylor (table)
open Jet (Fields Laws Solvers layers)
open Word.Arm (Sampling)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)

include b

theorem segment (k r : ℕ) (hr : 0 < r) :
    ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ {z t M i : ℕ}, z ≤ 1 → z+t ≤ R s → i ≤ t → ∀ n ≤ combine M m,
      let j := R s+z+i
      let B := C*(1+(M:ℝ))^a*exp (γ*t)
      let W := Marginal.weight (fun n => layers hκ (hq s) (Y s x) n j) n
      let p := table (q s j) (positive (hq s j) hκ) (box n)
      BoundedJet p k r B W ∧
        ∀ {I : Type} (d : Word A n → I), BoundedJet p k r B
          (fun y => (project univ p.mass d W y)⁻¹) := by
  obtain ⟨d,hd⟩ := Marginal.Series.weight b k r hr
  refine ⟨1+d,fun γ hγ => ?_⟩
  obtain ⟨V,hV,hv⟩ := hd (scale γ 1) (scale_pos hγ 1)
  refine ⟨Time.factor (max 1 V) d m * exp γ,one_le_mul_of_one_le_of_one_le
    (Time.room (le_max_left ..) d m) (Real.one_le_exp hγ.le),?_⟩
  filter_upwards [hv] with s hs x hx z t M i hz ht hi n hn
  have h := hs x hx (R s+z+i) (by omega) n
  have hp := bound hV hγ d m M (R s) hz hi hn
  exact ⟨h.1.mono hp,fun {_} f => (h.2 f).mono hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Weight
end
