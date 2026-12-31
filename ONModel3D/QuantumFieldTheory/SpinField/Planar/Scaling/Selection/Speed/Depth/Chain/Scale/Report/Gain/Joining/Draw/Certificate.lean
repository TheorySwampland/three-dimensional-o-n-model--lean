module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Locality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Aligned

/-! One paired redraw works simultaneously for the local terms
of the coarse score and for the local marginal tests of the
next fine trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Trial (Pairing)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}
variable [Fintype C] [Fintype V] {M M' : ℕ} {δ c A₀ : ℝ}

theorem certificate (hκ : 0 < κ)
    (hw : W.Presents J u v F p l L' L κ D) (hg : W.Guarded J p l c D)
    (g : Fits m l H d L' L (M'*L'^4) (M*L^4) R' R)
    (hf : ∀ t, ∃ f, Ranked W p l t H f)
    (hb : ∀ {n}, Sequence s R n → price n R' R κ D ≤ A₀)
    (ht : ∀ {n}, Sequence s R n → n*(D*(1+(l:ℝ))^3*Real.exp (-(c*l))) ≤ δ) :
    ∃ T, J.Aligned T L M ∧ J.Draw T u v F L' L M' M A₀ δ := by
  choose f hf using hf
  choose n r hs using fun t => (hf t).schedule
  let T : Θ → Pairing V Ω R := fun t => (hs t).sample hw.complete J.Q
  have ho : H*l ≤ R := by have := g.path_small; omega
  have ht' (t : Θ) : ∑ j, ((r t).process W p l t).toll J.Q j ≤ δ :=
    ((hs t).charge hg).trans (ht (r t))
  have ha : J.Aligned T L M := by
    intro i hi
    by_cases he : i ∈ box (2*R+2*(M*L^4))
    · exact .inl fun t => (hs t).local_near hw g hi he
    exact .inr ⟨fun t => (hs t).local_far hw g hi he,
      fun _ _ hm => matches_slice he g.read hm⟩
  exact ⟨T,ha,
    fun t _ _ hm => (hs t).right hw ho hm,
    fun t => (hs t).self hw (ht' t),
    fun t _ _ hm _ _ hp => (hs t).outer_pair hw g hm hp,
    ha.localA,
    fun t j _ => (hs t).local_fine hw g j,
    fun t _ _ hm _ _ hp => (hs t).score_bound hw g hκ (hb (r t)) hm hp,
    fun t => (hs t).comparison hw g hκ (ht' t)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
