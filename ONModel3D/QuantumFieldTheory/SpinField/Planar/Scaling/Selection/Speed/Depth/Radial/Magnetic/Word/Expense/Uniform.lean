module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record

/-! Enumerate a finite superset of the ready words at each fixed depth and combine their costs before the moving window begins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1000000

open Critical Filter Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox thickness shell Index axis)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k n : ℕ} {K : Channel (width m) A} {w : List Signal.Mark}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {S : Finset Site}
    {mark : Fin 2 → A → ℝ} {δ M : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w

namespace Fixed

def alphabet (m j : ℕ) : Finset Signal.Mark :=
  box (extentBox m j) ×ˢ (range (width m * width m^j+1) ×ˢ univ)

def words (m j : ℕ) : Finset (List Signal.Mark) :=
  (range (j+1)).biUnion fun t =>
    univ.image fun f : Fin t → ↥(alphabet m j) => List.ofFn fun i => (f i).val

theorem contained (h : Record K g j w) : w ∈ words m j := by
  have hh (i : Index w) : w.get i ∈ alphabet m j := by
    refine mem_product.mpr ⟨h.parcel.inside (Survey.included K Y w i ?_),
      mem_product.mpr ⟨mem_range_succ_iff.mpr (h.upper i),mem_univ _⟩⟩
    simp [Survey.support]
  let v (i : Fin w.length) : ↥(alphabet m j) := ⟨w.get i,hh i⟩
  exact mem_biUnion.mpr ⟨w.length,mem_range_succ_iff.mpr h.parcel.count,
    mem_image.mpr ⟨v,mem_univ _,List.ofFn_get w⟩⟩

variable [MeasurableSpace A]

theorem increase {q : Letters A} {x : X} {R : ℝ}
    (h : Survey.Paid K Y mark w U s (-(j:ℤ)) q x k n M) (he : M ≤ R) :
    Survey.Paid K Y mark w U s (-(j:ℤ)) q x k n R :=
  ⟨h.1.trans he,fun i => (h.2 i).trans he⟩

variable [MeasurableSingletonClass A] [Nonempty A]

theorem uniform (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (h : ∀ i S w, Meet.BoundedCoeff l (U i S w)) (ha : ∀ s i, Baseline U s i)
    (D k n : ℕ) (E : ℝ) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ j < D, ∀ w, Record K g j w → ∀ x, ‖x‖ ≤ 1 →
      ∀ q : Letters A, (∀ i : Index w, Real.exp (-E*j) ≤ Real.sqrt (Profile.base
        (Profile.test U s (-(j:ℤ)) (Survey.reference K (shell m g (thickness 4 j)) mark w i)))) →
      Survey.Paid K (shell m g (thickness 4 j)) mark w U s (-(j:ℤ)) q x k n M := by
  let P (j : ℕ) (w : List Signal.Mark) (M : ℝ) (s : ℕ) :=
    ∀ x, ‖x‖ ≤ 1 → ∀ q : Letters A, (∀ i : Index w, Real.exp (-E*j) ≤ Real.sqrt (Profile.base
      (Profile.test U s (-(j:ℤ)) (Survey.reference K (shell m g (thickness 4 j)) mark w i)))) →
      Survey.Paid K (shell m g (thickness 4 j)) mark w U s (-(j:ℤ)) q x k n M
  have hm (j w s) : Monotone fun R => P j w R s := fun _ _ hab hh x hx q hv =>
    increase (hh x hx q hv) hab
  obtain ⟨M,hM,he⟩ := aggregate (l := l) (range D)
    (fun j M s => ∀ w ∈ words m j, P j w M s)
    (fun j s _ _ hab hh w hw => hm j w s hab (hh w hw))
    (fun j _ => aggregate (words m j) (P j) (hm j)
      (fun w _ => reserve g j h ha K mark w k n (Real.exp_pos _)))
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with s hs j hj w hw
  exact hs j (mem_range.mpr hj) w (contained hw)

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
