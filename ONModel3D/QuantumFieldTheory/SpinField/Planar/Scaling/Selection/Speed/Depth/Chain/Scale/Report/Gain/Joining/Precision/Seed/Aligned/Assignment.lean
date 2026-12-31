module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Append

/-! A translated assignment uses the same letters on the chosen support
and on its complement. The two parts meet in their original order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow
open Acceleration
open Acceleration.Support (Space displace)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X X' Y Y' : Finset Site} {z : Site}
    {θ : Wide} {l : ℕ} {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Acceleration.Start (Source)

theorem assigned_slide (S : Source F u r θ V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0}) (U : Site → A → Space F (r/2) r {0})
    (v : V) {c : ↥X → A} {c' : ↥X' → A}
    (e : Register.shift z X = X') (f : Register.shift z Y = Y')
    (hy : Y ⊆ X) (hy' : Y' ⊆ X') (h : Y.card = l) (h' : Y'.card = l)
    (hv : ∀ x a, J (z+x) a v = J x a v) (hu : ∀ x a, U (z+x) a = U x a)
    (hc : ∀ i : ↥X, ∀ j : ↥X', j.val = z+i.val → c' j = c i) :
    assigned S J U hy' h' c' (fun _ => v) =
      displace e (assigned S J U hy h c (fun _ => v)) := by
  have g : Register.shift z (X \ Y) = X' \ Y' := by
    rw [← e, ← f]
    exact Finset.map_sdiff X Y
  let d := splitEquiv A hy c
  let d' := splitEquiv A hy' c'
  have hs : ∀ i : ↥Y, ∀ j : ↥Y', j.val = z+i.val → d'.1 j = d.1 i :=
    fun i j hij => hc ⟨i.val, hy i.property⟩ ⟨j.val, hy' j.property⟩ hij
  have hb : ∀ i : ↥(X \ Y), ∀ j : ↥(X' \ Y'), j.val = z+i.val → d'.2 j = d.2 i :=
    fun i j hij => hc ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩
      ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩ hij
  change Append.extend θ S.pos S.lower hy' (background S U (rest (X' \ Y')) d'.2)
      ((choice S J d'.1).chosen Y' l h' (fun _ => v)) =
    displace e (Append.extend θ S.pos S.lower hy (background S U (rest (X \ Y)) d.2)
      ((choice S J d.1).chosen Y l h (fun _ => v)))
  rw [rest_slide S U g hu hb, choice_slide S J v f h h' hv hs]
  exact Append.extend_slide θ S.pos S.lower e f g hy hy' _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
