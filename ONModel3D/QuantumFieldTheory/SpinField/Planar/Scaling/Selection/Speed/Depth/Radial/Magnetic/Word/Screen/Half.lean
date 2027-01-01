module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Strip

/-! Retain only letters on the two visible sides of a chosen strip. The sheet on the gap itself may use arbitrary filler letters. -/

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

structure Half (p : Ω → ℝ) (f : Ω → Sheet N A) (b : Ω → B) (u : Ω → U) (v : Ω → V)
    (z : Site) (R : ℕ) (L : Band) (i : Fin (k+1)) (δ : ℝ) (Ξ : Type) [Fintype Ξ] where
  read : Ω → Ξ
  law : Ξ → ℝ
  a : Ξ → B
  c : Ξ → U
  d : Ξ → V
  sheet : Ξ → Sheet N A
  switch : Ξ → Ξ → Ξ
  push : Cross.Push p law read
  base : b = a ∘ read
  inner : u = c ∘ read
  outer : v = d ∘ read
  nonneg : ∀ x, 0 ≤ law x
  cut : Shield.Cut univ a c d switch (fun _ => 1)
  mix : Shield.mix univ law a switch δ
  near : ∀ x (j : ↥(box (4*N))), j.val-z ∈ box (combine (low L i) R) → f x j = sheet (read x) j
  far : ∀ x (j : ↥(box (4*N))), j.val-z ∉ box (combine (high L i) R) → f x j = sheet (read x) j
  swap : ∀ x y, a x = a y →
    ∀ j : ↥(box (4*N)), j.val-z ∈ box (combine (low L i) R) → sheet (switch x y) j = sheet y j
  keep : ∀ x y, a x = a y →
    ∀ j : ↥(box (4*N)), j.val-z ∉ box (combine (high L i) R) → sheet (switch x y) j = sheet x j

namespace Half

variable (e : Half p f b u v z R L i δ Ξ) (h : Room N k r z R L)
    (hp : LocalDensity q (order k) N r K W P)

include h hp

theorem same (t : Option ↥(box N)) (ht : assign k r z R L t ≠ some i) (x : Ω) :
    input W P f t x = input W P e.sheet t (e.read x) := by
  apply respects hp
  rcases h.side i t ht with hn|hf
  · exact fun j hj => e.near x j (hn j hj)
  · exact fun j hj => e.far x j (hf j hj)

theorem fixed (t : Option ↥(box N)) (ht : assign k r z R L t ≠ some i) :
    Shield.Preserved univ e.a e.switch (fun x => Shield.tilt (input W P e.sheet t x)) := by
  intro x _ y _ hb
  dsimp only
  rcases h.side i t ht with hn|hf
  · have hs (x y : Ξ) (he : e.a x = e.a y) :
        input W P e.sheet t (e.switch x y) = input W P e.sheet t y :=
      respects hp t fun j hj => e.swap x y he j (hn j hj)
    rw [hs x y hb,hs y x hb.symm,mul_comm]
  have hs (x y : Ξ) (he : e.a x = e.a y) :
      input W P e.sheet t (e.switch x y) = input W P e.sheet t x :=
    respects hp t fun j hj => e.keep x y he j (hf j hj)
  rw [hs x y hb,hs y x hb.symm]

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
