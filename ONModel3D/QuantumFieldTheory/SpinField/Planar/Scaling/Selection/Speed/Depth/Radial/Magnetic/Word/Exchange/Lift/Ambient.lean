module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Read
import Mathlib.Tactic.Ring

/-! Enlarge the ambient cylinder of a formal test. Tests specified on two different finite sets can be compared on ordinary full configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

def view (S : Finset Site) (w : Site → A) : ↥S → A := fun i => w i.val

omit [Fintype A] in
theorem onto [Nonempty A] (S : Finset Site) : Function.Surjective (view (A := A) S) := by
  intro y
  refine ⟨fun i => if hi : i ∈ S then y ⟨i,hi⟩ else Classical.choice inferInstance,?_⟩
  exact funext fun i => dite_eq_left i.property

theorem lift (h : Baseline U s n) (hc : Consistent U s n)
    (ht : S ⊆ T) (x : X) (f : (↥S → A) → Direction) :
    (table h S x).law f = (table h T x).law (f ∘ Meet.Reading.project ht) := by
  let p (z : ↥S → A) (y : ↥S → A) : ℝ := if y = z then 1 else 0
  have he {V : Finset Site} (g : (↥V → A) → (↥S → A)) :
      (table h V x).law (f ∘ g) =
        ∑ z, Profile.test U s n (p z ∘ g) x * f z := by
    simp only [Profile.test,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp [p,table]
  have hz := he (id : (↥S → A) → (↥S → A))
  simp only [Function.comp_id] at hz
  rw [hz,he]
  exact sum_congr rfl fun z _ => by rw [hc ht]

theorem same [Nonempty A] (h : Baseline U s n) (hc : Consistent U s n)
    (x : X) {f : (↥S → A) → Direction} {g : (↥T → A) → Direction}
    (he : ∀ w : Site → A, f (view S w) = g (view T w)) :
    (table h S x).law f = (table h T x).law g := by
  rw [lift h hc (show S ⊆ S ∪ T from subset_union_left),
    lift h hc (show T ⊆ S ∪ T from subset_union_right)]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨w,rfl⟩ := onto (S ∪ T) y
  exact he w

def moved (v : Site) (f : (↥S → A) → ℝ) :
    (↥(StatisticalMechanics.move v S) → A) → ℝ :=
  fun y => f (crop (z := v) (W := S) Subset.rfl y)

theorem translate [Nonempty A] (hc : Consistent U s n)
    (v : Site) {f : (↥S → A) → ℝ} {g : (↥T → A) → ℝ}
    (he : ∀ w : Site → A, f (view S (fun i => w (v+i))) = g (view T w)) :
    Profile.test U s n (moved v f) = Profile.test U s n g := by
  apply Leaf.same_test hc
  intro y
  obtain ⟨w,rfl⟩ := onto (StatisticalMechanics.move v S ∪ T) y
  exact he w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
