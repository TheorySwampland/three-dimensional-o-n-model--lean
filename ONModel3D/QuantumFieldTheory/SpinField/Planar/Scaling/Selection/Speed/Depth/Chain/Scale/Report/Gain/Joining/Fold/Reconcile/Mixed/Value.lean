module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Panel

/-! The original private report is kept intact. Exactly the complementary coordinates use unpredicted point values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Finset TreeJet WordJet Reference
open Density.Still (channel values gate)
open Lag.Puncture (signal original)
open Lag.Puncture.Condition (predicted)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {Y : Signal.Mark → ℕ × Finset Site}
    {v w : List Signal.Mark} {S : Finset Site}

def raw (hv : ∀ i : Index v, (v.get i).1 ∈ S)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X)
    (i : Index v) (y : ↥S → A) :=
  original mark U s j x (v.get i) (y ⟨(v.get i).1,hv i⟩)

def value (h : Survey.sites K Y w ⊆ S) (hv : ∀ i : Index v, (v.get i).1 ∈ S)
    (d : Index w ↪ Index v) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X) :=
  report (channel h)
    (values (Survey.panel K Y mark w) (Profile.test U s (-(j:ℤ))) x (univ : Finset (Index w))) *
      ∏ i ∈ univ \ univ.map d, raw hv mark U s j x i

variable {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {s j : ℕ} {x : X}
    {d : Index w ↪ Index v}

theorem projected (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (h : Survey.sites K Y w ⊆ S) (hv : ∀ i : Index v, (v.get i).1 ∈ S) :
    value h hv d mark U s j x =
      (∏ i, predicted (table hb S x) (gate h) (signal h mark U s j x) i) *
        ∏ i ∈ univ \ univ.map d, raw hv mark U s j x i :=
  congrArg (· * ∏ i ∈ univ \ univ.map d, raw hv mark U s j x i)
    (Lag.Puncture.projected_product hb hc h mark x univ)

theorem common (h : Survey.sites K Y w ⊆ S) (hv : ∀ i : Index v, (v.get i).1 ∈ S)
    (hd : ∀ i, v.get (d i) = w.get i) (i : Index w) :
    signal h mark U s j x i = raw hv mark U s j x (d i) := by
  funext y
  let z := fun p : Signal.Mark => original mark U s j x p
  have he (p q : Signal.Mark) (hp : p.1 ∈ S) (hq : q.1 ∈ S) (e : p = q) :
      z p (y ⟨_,hp⟩) = z q (y ⟨_,hq⟩) := by subst q; rfl
  exact he _ _ _ _ (hd i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
