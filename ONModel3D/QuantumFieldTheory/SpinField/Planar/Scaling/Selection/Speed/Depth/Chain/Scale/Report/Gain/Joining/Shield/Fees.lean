module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Wall

/-! Specialize the annular comparison to a single
fine symbol. All private coarse symbols are retained, even at sites
whose fine symbol has already been disclosed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

variable [Nonempty F] [Nonempty C]

theorem show_test (hi : i ∈ V) (W S : Finset Site) :
    Test (Trace.window 0 i) W S (Trace.shown (A := F) (B := C) (S := V) S)
      (Trace.symbol i) (Trace.nearby W) := by
  constructor
  · intro x y h
    rw [Trace.symbol,Trace.symbol,Trace.fill_apply x hi,Trace.fill_apply y hi,
      h _ (Trace.window_self 0 i)]
  · intro x y h j hj
    have hh := congrFun h j
    simp only [Trace.nearby,ite_eq_left (mem_sdiff.mp hj).1] at hh
    refine ⟨fun hs => ?_,fun _ => by simpa only [Trace.shown] using congrArg Prod.snd hh⟩
    simpa only [Trace.shown,ite_eq_left hs] using congrArg Prod.fst hh
  · intro x y ht hs
    funext j
    by_cases hj : j.val ∈ W
    · simp only [Trace.nearby,ite_eq_left hj]
      by_cases h' : j.val ∈ Trace.window 0 i
      · simp only [Trace.shown,ht j h']
      exact hs j (mem_sdiff.mpr ⟨hj,h'⟩)
    simp only [Trace.nearby,ite_eq_right hj]
  intro x y ht he
  funext j
  by_cases hj : j.val ∈ W
  · simpa only [Trace.nearby,ite_eq_left hj] using congrFun ht j
  simp only [Trace.shown,he j hj]

variable [Fintype F] [MeasurableSpace F] [Fintype C] [MeasurableSpace C]
    {z : Letters (F × C)} {c B : ℝ}

def Decay (d D c B : ℝ) := ∀ n : ℕ, D*(1+(n:ℝ))^3*exp (-(d*n)) ≤ B*exp (-(c*n))

theorem Wall.fees (h : Wall z d D) (he : Decay d D c B) : Trace.ScreenAt z c B := by
  intro n hn V S i _ _ hw
  exact (h (m := 0) (by omega) (by omega) hw S _ _ _
    (show_test (hw (Trace.window_self n i)) _ _)).trans (he n)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSingletonClass F]

omit [MeasurableSingletonClass A] in
theorem Across.barriers {r : Route A F} {p : Letters F}
    (h : Across d D r p) (he : Decay d D c B) : Trace.Barriers c B r p := by
  induction r with
  | last K => exact fun z q hz => Wall.fees (h z q hz) he
  | next K r ih =>
    intro z q hz
    obtain ⟨hu,hv⟩ := h z q hz
    exact ⟨hu.fees he,ih hv⟩

theorem Complete.shielded {r : Route A (Word A m)} {p : Letters A}
    (h : Complete r p d D) (he : Decay d D c B) : Trace.Shielded r p c B :=
  fun x hx => (h x hx).barriers he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
