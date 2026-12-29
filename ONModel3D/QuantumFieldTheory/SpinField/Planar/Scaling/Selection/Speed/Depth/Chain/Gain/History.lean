module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Masked

/-! Full probability rows remain continuous through each accepted
step and each reset. The finite block update is a sum of products
of continuous input masses with fixed output masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory NonGaussian
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (one child grouped)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

theorem one_continuous {A : Type} [Fintype A] {l : ℕ} (P : Sensor A 0 l) (m : ℕ)
    (K : Site → Word A m → Law A) (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a)) :
    ∀ i a, Continuous (fun σ => ((one P m K).output.read σ i).mass a) := by
  intro i a
  simp only [one,Recovery.Layer.Band.Tree.output,grouped,Law.bind_mass,Law.mean,Law.array]
  exact continuous_finsetSum _ fun y _ =>
    (continuous_finsetProd _ fun j _ => hp (child m i j) (y j)).mul continuous_const

theorem stair_continuous {I A : Type} [Fintype A] (ν : ProbabilityMeasure Ω)
    (l : ℕ) (f : I → RealTest) (j : I → Fin 2) (T : (I → ℝ) → Law A)
    (hT : ∀ a, Continuous (fun x => (T x).mass a)) :
    ∀ i a, Continuous (fun σ => ((Stair.sensor ν 0 l f j T hT).read σ i).mass a) :=
  fun i a => (hT a).comp (Stair.continuous_readings ν 0 l f j i)

theorem report_continuous {A : Type} [Fintype A] {r : ℕ}
    (P : ℕ → Prop) {K : Reference.Channel (width r) A} (hK : Meet.Mixing.Interior K)
    {U : Reference.Reader A} (hU : Tight U) {S : LatticeFamily} (hS : IsRawField S)
    (z : Spacing → Spacing) (L : ℕ)
    (hi : ∀ l i a, Continuous (fun σ => ((sensor hU hS z l).read σ i).mass a)) (n : ℕ) :
    ∀ i a, Continuous (fun σ => ((report P hK hU hS z L n).read σ i).mass a) := by
  induction n with
  | zero => exact hi L
  | succ n ih =>
    by_cases hn : P n
    · simpa only [report,hn,↓reduceIte] using
        one_continuous (report P hK hU hS z L n) r (Meet.Terminal.rule hK) ih
    · simpa only [report,hn,↓reduceIte] using hi (radius r L (n+1))

theorem masked_continuous {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (P : ℕ → Prop) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (L n : ℕ) :
    ∀ i a, Continuous (fun σ => ((masked hν hS h hψ P freq g m z t L n).read σ i).mass a) := by
  unfold masked
  refine report_continuous P _ _ hS (boxUnit hν) L ?_ n
  intro l
  rw [Tagged.original hν hS h hψ freq]
  exact stair_continuous ν l (Tag.menu ψ f) Prod.snd _ (Tag.channel_continuous e R freq h.continuous)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
