module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Half

/-! Every nonempty deletion is realized on one of its reduced carriers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Critical Reference PowerSeries Finset WordJet
open Magnetic.Word.Survey (Sheet LocalDensity)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {q : Letters A}
    {N k r : ℕ} {K : ℝ} {W : Sheet N A → Direction}
    {P : ↥(box N) → Sheet N A → Direction}

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Band (gap low high)
open StatisticalMechanics
variable {z : Site} {R : ℕ} {L : Band}

variable {Ω Ξ B U V : Type} [Fintype Ω] [Fintype Ξ]
    {p : Ω → ℝ} {f : Ω → Sheet N A} {b : Ω → B} {u : Ω → U} {v : Ω → V}
    {δ : ℝ} {i : Fin (k+1)}

theorem strips (h : Room N k r z R L) (hp : LocalDensity q (order k) N r K W P)
    (he : ∀ i : Fin (k+1), ∃ (Ξ : Type) (_ : Fintype Ξ), Nonempty (Half p f b u v z R L i δ Ξ)) :
    Strips p b u v univ univ (assign k r z R L) (input W P f) δ := by
  refine ⟨?_,?_⟩
  · intro a _
    cases assign k r z R L a <;> simp
  rintro J _ ⟨i,hi⟩
  obtain ⟨Ξ,_,⟨e⟩⟩ := he i
  let D := univ.filter fun t : Option ↥(box N) => assign k r z R L t ∈ (univ \ J).insertNone
  have hh (t) (ht : t ∈ D) : assign k r z R L t ≠ some i := by
    have hv := (mem_filter.mp ht).2
    intro ha
    rw [ha] at hv
    exact (mem_sdiff.mp (some_mem_insertNone.mp hv)).2 hi
  let F := fun t x => Shield.tilt (input W P e.sheet t x)
  rw [Shield.retain_eq]
  refine ⟨Ξ,_,e.read,e.law,e.a,e.c,e.d,fun x => ∏ t ∈ D, F t x,e.switch,
    e.push,e.base,e.inner,e.outer,?_,e.nonneg,?_,e.mix⟩
  · funext x
    refine prod_congr ?_ ?_
    · ext t
      simp [D]
    intro t ht
    exact congrArg Shield.tilt (e.same h hp t (hh t ht) x)
  exact ⟨e.cut.base,e.cut.inside,e.cut.outside,
    Shield.Preserved.prod (F := F) fun t ht => e.fixed h hp t (hh t ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
