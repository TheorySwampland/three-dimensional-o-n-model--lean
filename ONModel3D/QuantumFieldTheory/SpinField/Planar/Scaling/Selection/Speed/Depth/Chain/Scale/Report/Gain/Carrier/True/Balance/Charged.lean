module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent

/-! One step of a potential with prescribed finite source. An additive
constant in a finite source is immaterial for the translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {k m : ℕ} {p p' : Letters A} {K : Channel (width m) A}
    {hh : Homogeneous p} {hh' : Homogeneous p'} {hs : K.push p = p'}
    {hp : ∀ S x, 0 < entries p S x} {hp' : ∀ S x, 0 < entries p' S x}
    {μ : Schedule} {r : Route A (Word A m)} {f f' : ∀ n, Word A n → ℝ} {d D e E : ℝ}

def Charged (μ : Schedule) (r : Route A (Word A m)) (hh : Homogeneous p) (hh' : Homogeneous p')
    (hp : ∀ S x, 0 < entries p S x) (hp' : ∀ S x, 0 < entries p' S x) (hs : K.push p = p')
    (k : ℕ) (d D : ℝ) (f f' : ∀ n, Word A n → ℝ) : Prop :=
  ∃ U : Hilbert p', Decays p' k d D (canon hp' U) ∧
    Couple.Shifts hh' k d D (summed p' f' - (advance hh hp hs (summed p f) + U)) ∧
    ∀ N : ℕ, 16 ≤ N → ∃ c : ℝ, NormLE p' k (D*exp (-(d*N)))
      (U - (Hilbert.tests p').expand (box N) (fun y => source μ r p p' hp hp' N y + c))

theorem Charged.mono (h : Charged μ r hh hh' hp hp' hs k d D f f') (he : e ≤ d) (hE : D ≤ E) :
    Charged μ r hh hh' hp hp' hs k e E f f' := by
  obtain ⟨U,hU,hS,hN⟩ := h
  refine ⟨U,hU.mono le_rfl he hE,hS.mono le_rfl he hE,fun N hn => ?_⟩
  obtain ⟨c,hc,hb⟩ := hN N hn
  exact ⟨c,hc,hb.trans (mul_le_mul hE (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))) (Real.exp_pos _).le
    (hU.nonneg.trans hE))⟩

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem routeScreen.mono {N : ℕ} {s : Route A F} {u : UniqueCFT.Report.Law (Word F N)}
    (h : routeScreen μ N d D s u) (hD : 0 ≤ D) (he : e ≤ d) (hE : D ≤ E) :
    routeScreen μ N e E s u := by
  have ht (j : ℕ) : D * exp (-(d*j)) ≤ E * exp (-(e*j)) := mul_le_mul hE
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))))
    (Real.exp_pos _).le (hD.trans hE)
  induction s with
  | last K => exact fun j v W hw => (h j v W hw).trans (ht j)
  | next K s ih => exact ⟨fun j v W hw => (h.1 j v W hw).trans (ht j),ih h.2⟩

theorem Screened.mono (h : Screened μ r p hp d D) (hD : 0 ≤ D) (he : e ≤ d) (hE : D ≤ E) :
    Screened μ r p hp e E :=
  fun N => (h N).mono hD he hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
