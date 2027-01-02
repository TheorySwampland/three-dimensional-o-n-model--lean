module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Row

/-! Preserve the joint masses and every subproduct in addition to the full conditioned sum. Thus a single signed comparison can transport moment estimates at any fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

open Actual
open Lag.Panel (Same localWords)
variable [Fintype A] {T T' : FormalMultilinearSeries ℝ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Meet.Reading.Tests A E} {a : E →L[ℝ] ℝ} {u : Row D X}

structure Aligned (P : Profile.Panel A) (U : ℤ → Expansion ℕ A X) (s j s' j' k : ℕ)
    (R : FormalMultilinearSeries ℝ X X) : Prop where
  series : ∀ x : X, ∀ d ≤ k,
    coeff d (replace R (P.series (Profile.test U s' (-(j':ℤ)))) x) =
      coeff d (P.series (Profile.test U s (-(j:ℤ))) x)
  original : ∀ mark : Fin 2 → A → ℝ, ∀ p : Signal.Mark, ∀ z : A, ∀ x : X, ∀ d ≤ k,
    coeff d (replace R (fun y => Lag.Puncture.original mark U s' j' y p z) x) =
      coeff d (Lag.Puncture.original mark U s j x p z)
  mass : ∀ o : P.Ω, Profile.base (Profile.test U s (-(j:ℤ)) (P.joint o)) =
    Profile.base (Profile.test U s' (-(j':ℤ)) (P.joint o))
  product : ∀ o : P.Ω, ∀ S : Finset P.I, ∀ x : X, ∀ d ≤ k,
    coeff d (replace R (fun y => ∏ i ∈ S, P.leg (Profile.test U s' (-(j':ℤ))) o i y) x) =
      coeff d (∏ i ∈ S, P.leg (Profile.test U s (-(j:ℤ))) o i x)

theorem product (h : Same T U V s j) (ht : T 0 = 0)
    (P : Profile.Panel A) (o : P.Ω) (S : Finset P.I) :
    replace T (fun x => ∏ i ∈ S, P.leg (Profile.test V s (-(j:ℤ))) o i x) =
      fun x => ∏ i ∈ S, P.leg (Profile.test U s (-(j:ℤ))) o i x := by
  funext x
  have hg : ∀ a : P.Test, Graded (Profile.test V s (-(j:ℤ)) a) := Profile.test_graded _ _ _
  rw [replace_path,Profile.path_prod (line_zero ht x)
    (u := P.leg (Profile.test V s (-(j:ℤ))) o) (fun i _ => P.graded_leg _ hg o i)]
  refine prod_congr rfl fun i _ => ?_
  rw [← replace_path,leg (P := P) ht hg]
  simp only [h.test ht]

theorem aligned (hv : Same T U (localWords a u) s j)
    (hv' : Same T' U (localWords a u) s' j')
    (ht : T 0 = 0) (ht' : T' 0 = 0) (hr : R 0 = 0)
    (hm : Lag.Align.Through k (T'.comp R) T) (P : Profile.Panel A) :
    Aligned P U s j s' j' k R := by
  refine ⟨fun x _ hn => compare hv hv' ht ht' hr hm P x hn,
    fun mark p z x _ hn => original_at hv hv' ht ht' hr hm mark p z x hn,?_,?_⟩
  · intro o
    rw [← hv.test ht,← hv'.test ht',base T (Profile.test_graded _ _ _ _),
      base T' (Profile.test_graded _ _ _ _)]
    rfl
  intro o S x n hn
  rw [← congrFun (product hv ht P o S) x,← product hv' ht' P o S,Lag.replace_replace hr]
  let f := fun y => ∏ i ∈ S, P.leg (Profile.test (localWords a u) s (-(j:ℤ))) o i y
  change coeff n (replace (T'.comp R) f x) = coeff n (replace T f x)
  rw [replace,replace,Profile.ray,Profile.ray,coeff_mk,coeff_mk,
    (Lag.Align.Through.refl k (Arm.represent f)).comp hm n hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
