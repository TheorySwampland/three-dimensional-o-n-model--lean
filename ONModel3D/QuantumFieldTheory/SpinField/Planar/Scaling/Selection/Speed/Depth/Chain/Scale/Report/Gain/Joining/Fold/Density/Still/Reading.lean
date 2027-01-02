module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Retain

/-! The sparse second moment of the joint report pays for the additional test. One power in the clipping exponent covers this moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : Profile.Panel A} {G : T.Test → X → Direction}
    {x : X} {E : Finset T.I} {n : ℕ} {H M : ℝ}
open Meet.Mixing (mean)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {W : ℤ → Reference.Expansion ℕ A X}
    {q : Letters A} {s : ℕ} {t : ℤ}

theorem reduction (M H B : ℝ) (j n : ℕ) :
    exp j * H * charge B (-(M+1)) j n = H * charge B (-M) j n := by
  have he : exp j * exp (-(M+1)*j) = exp (-M*j) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold charge
  rw [← he]
  ring

set_option maxHeartbeats 1300000 in
theorem reading (h : Survey.sites K Y w ⊆ S)
    (hb : Baseline W s (-(j:ℤ)))
    (he : ∀ V, Profile.base ∘ Profile.test W s (-(j:ℤ)) (S := V) = mean q V)
    (x : X) (mark : Fin 2 → A → ℝ) (E : Finset (Survey.Index w))
    (hB : 1 ≤ B) (hε : 0 < ε) (M : ℝ)
    (hf : let T := Survey.panel K Y mark w
          ∑ o ∈ T.atoms, mean q T.sites (T.joint o) *
            testNorm k 1 (values T (Profile.test W s (-(j:ℤ))) x E o)^(2+Crop.extra (M+1) ε 2) ≤
              (exp (ε/2*j)*B^E.card)^(2+Crop.extra (M+1) ε 2))
    {I : Type} [Fintype I] (P : Kernel (↥S → A) I)
    (hp : Survey.sparseCost ((selected h E).join P).prob W s (-(j:ℤ)) x k 2 ≤ exp j)
    (g : I → Direction) (hH : 0 ≤ H) (hg : ∀ i, testNorm k 1 (g i) ≤ H) :
    let T := Survey.panel K Y mark w
    let V := TreeJet.table hb S x
    let G := Profile.test W s (-(j:ℤ)) (S := T.sites)
    testNorm k 1 (V.law (report (channel h) (values T G x E) * report P g) -
      V.law (report (channel h) (clipped T G x E B ε k j) * report P g)) ≤
      H * charge B (-M) j E.card := by
  intro T V G
  have hm : V.price ((selected h E).join P) k 2 ≤ (exp j)^2 := by
    rw [TreeJet.table_price]
    exact hp.trans (le_self_pow₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by decide))
  rw [← reduction,values_selected mark G x E h,clipped_selected mark G x E h]
  refine pairing (M := M+1) hB hε ?_ (Real.exp_pos _).le hH hm hg
  rw [← selected_mass]
  simp only [retained_eq]
  exact (measured h hb he x mark (fun o =>
    testNorm k 1 (values T G x E o)^(2+Crop.extra (M+1) ε 2))).trans_le hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
