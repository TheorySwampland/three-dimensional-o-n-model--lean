module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Front

/-! Preserve the actual function on each finite mesh. The reference vacuum and every conditional information value are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y : H} {P Q R : VonNeumannAlgebra H} {M : Set ℂ → VonNeumannAlgebra H}
    {C : Conjugation H} {c : ℂ} {b i o u a : ℝ} {step : ℕ → ℝ}

open Refined.Cell (algebra envelope pieces)
open Refined.Valuation (observed)

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T : Set ℂ} {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ}

theorem restricted {α : Type} [DecidableEq α] [Fintype α]
    {N : Finset α → VonNeumannAlgebra H} {wide : α → α → Prop}
    {S : Finset α} {g : Finset α → ℝ}
    (hf : C.act Ω = Ω) (h : ∀ A, C.image (N A) = N A)
    (hw : Restricted N x Ω wide S g) : Restricted N (C.act x) Ω wide S g := by
  have ho (U A B) : observed N (C.act x) U A B = observed N x U A B := by
    have he := C.charge_eq hw.unit (N U) (N (U ∪ B)) (N A)
    rwa [h,h,h] at he
  have hc : Parity.cost N (C.act x) Ω = Parity.cost N x Ω :=
    funext fun A => reading hf (h A) x
  refine ⟨hw.base,(C.act.norm_map _).trans hw.unit,fun {U A B} ht => ?_⟩
  obtain ⟨hr,hl,hu⟩ := hw.reads ht
  rw [Parity.Represents,Parity.changeAt,hc,ho]
  exact ⟨hr,hl,hu⟩

theorem measurement (hf : C.act Ω = Ω) (h : Preserves C M)
    (hw : Window.Measurement M x Ω u a E T D f) :
    Window.Measurement M (C.act x) Ω u a E T D f := by
  have he (S) : C.image (algebra M (envelope u) D S) = algebra M (envelope u) D S :=
    h _ (isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      (pieces hw.chart.open_base hw.chart.bounded hw.chart.opened).opened i)
  exact ⟨⟨hw.chart,hw.ratio,hw.step,hw.small,hw.fine,hw.radial,hw.disk,hw.belt,hw.inside,
    restricted hf he hw.tested,hw.support⟩,hw.circles,hw.tiles⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality
end
