module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Half

/-! Any bijective label for the base report can be used on a reduced carrier, including a pair of center noise and observed shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet Critical
open Magnetic.Word.Survey (Sheet)
open Magnetic.Word.Screen (Half Band)
open Recovery.Layer.Band.Tree (combine)
open scoped Classical

variable {A Ω Ξ B C I J : Type} [Fintype Ω] [Fintype Ξ] {k R N : ℕ} {z : Site} {L : Band}
    {p : Ω → ℝ} {f : Ω → Sheet N A} {b : Ω → B} {u : Ω → I} {v : Ω → J}
    {δ : ℝ} {i : Fin (k+1)}

def relabel (e : B ≃ C) (a : Half p f b u v z R L i δ Ξ) :
    Half p f (e ∘ b) u v z R L i δ Ξ where
  read := a.read
  law := a.law
  a := e ∘ a.a
  c := a.c
  d := a.d
  sheet := a.sheet
  switch := a.switch
  push := a.push
  base := funext fun x => congrArg e (congrFun a.base x)
  inner := a.inner
  outer := a.outer
  nonneg := a.nonneg
  cut := ⟨fun x hx y hy h => congrArg e (a.cut.base x hx y hy (e.injective h)),
    fun x hx y hy h => a.cut.inside x hx y hy (e.injective h),
    fun x hx y hy h => a.cut.outside x hx y hy (e.injective h),
    fun x hx y hy h => a.cut.product x hx y hy (e.injective h)⟩
  mix := recode e a.mix
  near := a.near
  far := a.far
  swap := fun x y h => a.swap x y (e.injective h)
  keep := fun x y h => a.keep x y (e.injective h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
