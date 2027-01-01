module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Comparison

/-! Compare all actual sensed observations in a single moving window. No choice of the truncation order depends on a particular terminal alphabet or record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Track (Long)
open Magnetic.Word.Random (Kernel)
open Meet (PositiveScale window depth)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {K : Channel (width m) A} {U : ℤ → Reference.Expansion ℕ A X}
    {p z : ℕ → ℤ → Letters A} {l L : Filter ℕ} {T N j : ℕ → ℕ}
open Chain.Scale.Report (gap)
variable {a : ℕ → ℝ} {D : ℕ} {Z : Detector A X} {y : ℕ → X}

def Trial (l : Filter ℕ) (a : ℕ → ℝ) (K : Channel (width m) A)
    (p : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X) (y : ℕ → X) :=
  ∀ D : ℕ, 1 ≤ D → ∀ B M : ℕ, ∀ᶠ k in atTop, ∀ᶠ s in l,
    let j := depth a D s
    ∀ S ⊆ box (Probe.size B j), ∀ {I : Type} [Fintype I] (F : I → (↥S → A) → ℝ),
    ∀ n ≤ B*j, Survey.Sensed K (j^B) n (fun x t => F t x) →
      Profile.Panel.tested U s (-(j:ℤ)) (p s (-(j:ℤ))) (y s) univ F k ≤ a s^M

omit [MeasurableSingletonClass A] in
theorem trial [Nonempty A] (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (ht : ∀ D : ℕ, 1 ≤ D → Tendsto (depth a D) l atTop)
    (h : ∀ D : ℕ, 1 ≤ D → Comparison l a (depth a D) K p U y) :
    Trial l a K p U y := by
  intro D hD B M
  obtain ⟨C,hC,hr⟩ := Route.result hm hc B
  filter_upwards [h D hD C M hC] with k hk
  filter_upwards [hk,(ht D hD).eventually hr] with s hs hu j S hS I _ F n hn hf
  obtain ⟨t,ht,Q,hQ,hp⟩ := hu S hS (fun x i => F i x) n hn hf
  have he := hs t ht _ Q hp
  rw [hQ] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
