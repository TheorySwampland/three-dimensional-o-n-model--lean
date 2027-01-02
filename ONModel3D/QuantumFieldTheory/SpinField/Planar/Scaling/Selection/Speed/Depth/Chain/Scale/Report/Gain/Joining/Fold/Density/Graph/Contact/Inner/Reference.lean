module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Soft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading

/-! Recover both oriented reference insertions from the single physical two-site test. The second insertion is translated by the whole axial displacement, with the original local offset unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner

open Critical Network Network.Flow Finset MeasureTheory
open Flow.Mark (Space Book Leg)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open WordJet (Direction testNorm)
open PowerSeries (C coeff)
open scoped Matrix Classical Topology

variable {κ : Type} (F : Frame κ) (N : Tuning κ) (g : Sphere)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
open Reference (Expansion)
open Survey (Index)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

def reading (d : ℕ) (v : Site) :=
  Density.logChange (Profile.test U s (-(j:ℤ)) (Lag.pairTest mark d)) x
    (Density.hole U s j V x y v (Lag.pairTest mark d))

theorem reading_at (hc : TreeJet.Consistent U s (-(j:ℤ)))
    {b : ℕ} (K : Selection.Reference.Channel b A) (Y : Signal.Mark → ℕ × Finset Site)
    (p : List Signal.Mark) (i : Index p) (v : Site) :
    reading mark U s j V x y (p.get i).2.1 v =
      Lag.Puncture.reference (Survey.panel K Y mark p) U s j V x y v i := by
  have hi : Lag.pairSites (p.get i).2.1 ⊆ Survey.sites K Y p := by
    refine Subset.trans ?_ (Survey.included K Y p i)
    simp [Lag.pairSites,Survey.support]
  have hs : Density.region j v (Lag.pairSites (p.get i).2.1) ⊆
      Density.region j v (Survey.sites K Y p) :=
    union_subset_union (Subset.refl _) hi
  rw [reading,Lag.reference_read p mark K Y hc i,Density.larger U s j hc V x y v _ hs]
  rfl

def two (d : ℕ) (v : Site) :=
  C (1/2:ℝ) * (reading mark U s j V x y d v +
    reading mark U s j V x y d (Survey.axis d+v))

def oriented (g : Sphere) (n : ℕ) (d c : Fin 2) (sign : Bool) :=
  let r := distance F j g
  if d = c then cell F N g n (Signal.step F j)
    (fun v => reading mark U s j V x y r (if sign then v else Survey.axis r + v))
  else 0

variable (m : Column Direction)
    (ho : m.pair = oriented F N mark U s j V x y)

include ho in
theorem oriented_average (n : ℕ) (c d : Fin 2) :
    average m g c d n =
      if d = c then cell F N g n (Signal.step F j) (two mark U s j V x y (distance F j g))
      else 0 := by
  rw [average,ho]
  by_cases he : d = c
  · simp only [oriented,he,ite_true,Bool.false_eq_true,ite_false]
    let r := distance F j g
    let r₁ := reading mark U s j V x y r
    let r₂ := fun v => reading mark U s j V x y r (Survey.axis r + v)
    have hh : two mark U s j V x y r = C (1/2:ℝ) • (r₁+r₂) := rfl
    rw [hh,map_smul,map_add,smul_eq_mul]
    rfl
  simp only [oriented,ite_eq_right he,add_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner
end
