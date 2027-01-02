module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.LocalTest

/-! Use the local support of the true inserted observable to replace the full exterior by the clipped product, at the radius of the physical prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Reference TreeJet WordJet Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A]
    [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j k s g b : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {w : List Signal.Mark} {mark : Fin 2 → A → ℝ} {S V : Finset Site}
    {D : Set Site} {P : Kernel (↥S → A) I}
    {X₀ : (↥S → A) → Direction} {f : I → Direction}
    {x : X} {hb : Baseline U s (-(j:ℤ))} {ε H B M η : ℝ}

local notation "Y₀" => Survey.shell m g (Survey.thickness 4 j)
local notation "T₀" => Survey.panel K Y₀ mark w
local notation "Q₀" => table hb S x
local notation "G₀" => Profile.test U s (-(j:ℤ)) (S := Survey.sites K Y₀ w)

set_option maxHeartbeats 1800000 in
theorem restored (h : Survey.sites K Y₀ w ⊆ S) (E : Finset (Survey.Index w))
    (hr : Still.Restored K Y₀ mark w hb x k b B ε M)
    (hrecord : Expense.Record K g j w) (hS : S ⊆ box ⌈exp (b*(j:ℝ))⌉₊)
    (hV : V ⊆ S) (hb' : 1 ≤ b) (hc : j*Entry.cost 1 j+V.card ≤ j^b)
    (hp : Prediction Q₀ k (Arm.test ε k j) D P X₀ f H η)
    (he : 0 < ε) (hl : TreeJet.Local (↑V) X₀) :
    testNorm k (Arm.test ε k j) ((Q₀).law (report (Still.channel h)
      (Still.values T₀ G₀ x E) * X₀) - (Q₀).law (report (Still.selected h E)
      (fun o => Crop.cut B ε k j E.card (Still.retained mark G₀ x E o)) * X₀)) ≤
      Still.charge B ε j E.card*H*exp (-M*j) := by
  have hH := hp.link.left.nonneg
  have hg : Guard k 1 (↑V) X₀ (exp (ε*j)*H) :=
    ⟨mul_nonneg (exp_pos _).le hH,hl,fun z => (Expense.restore he k j (X₀ z)).trans
      (mul_le_mul_of_nonneg_left (hp.link.left.bound z) (exp_pos _).le)⟩
  refine (TreeJet.norm_scale (exp_pos _).le (TreeJet.test_le he k j) k _).trans ?_
  exact (hr.local_test hrecord hS h E hV hb' hc hg).trans_eq (by rw [Still.charge,Still.charge]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
