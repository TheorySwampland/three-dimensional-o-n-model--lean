module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Reading

/-! The same local form applies on the outside. All three exterior
approximations come from modular conjugation, and the two annuli
are simply interchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible)
open Read.Mix (direction direction_unit)
open Refined.Valuation (Grid)
open Refined.Parity (Bounded Tested Far Within)
open Belt (Nested Paid)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}
    {P Q R : VonNeumannAlgebra H} {p : Grid ι} {f : Finset ι → ℝ}

theorem Ladder.dual (h : Ladder P Q R Ω) (w : Vacuum Ω) (hP : Cyclic P Ω) :
    Ladder R.commutant Q.commutant P.commutant Ω := by
  have hQ := hP.mono h.first
  have hQ' := h.beyond.mono (anti h.last)
  refine ⟨anti h.last,anti h.first,w.modular.commutant (hQ.mono h.last) h.beyond h.hull,
    w.modular.commutant hQ hQ' h.disk,w.modular.commutant hP (hQ'.mono (anti h.first)) h.core,
    ?_,?_,?_⟩
  · rwa [VonNeumannAlgebra.commutant_commutant]
  · rw [opposite (P := Q) (Q := R) rfl]
    exact h.outer
  rw [opposite (P := P) (Q := Q) rfl]
  exact h.inner

theorem settings (h : Nested M I S O) (m : Parity.Bounded M Ω)
    (l : Ladder (M I) (M S) (M O) Ω) (hc : Cyclic (M I) Ω) :
    Setting M (S \ I) (O \ S) (M I) (M S) (M O) Ω ∧
    Setting M (S \ I) (O \ S) (M O).commutant (M S).commutant (M I).commutant Ω := by
  have hl : M (O \ I) ≤ M O := m.mono sdiff_subset
  have hr : M (O \ I) ≤ (M I).commutant :=
    m.local_comm (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj)
  refine ⟨⟨l,m,m.mono (empty_subset _),m.local_comm (disjoint_empty_left _),?_⟩,
    ⟨l.dual m.vacuum hc,m,m.local_comm (disjoint_empty_left _),?_,?_⟩⟩
  · rwa [strips h]
  · rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.mono (empty_subset _)
  rwa [strips h]

theorem input {X Y : Finset ι} (m : Setting M X Y P Q R Ω) (t : Tested M x Ω wide f)
    (h : Paid x P Q R) (a : Admissible R x Ω) : Input M X Y P Q R x Ω wide f := by
  refine ⟨ready m.ladder.last m.base.vacuum.unit ?_ a,prism t (a.mono m.base.vacuum.unit m.strip)⟩
  intro _
  rwa [direction_unit t.unit]

theorem inputs [TopologicalSpace.SeparableSpace H] (h : Nested M I S O) (t : Tested M x Ω wide f)
    (l : Ladder (M I) (M S) (M O) Ω) (hc : Cyclic (M I) Ω)
    (hi : Far wide p I Sᶜ) (ho : Far wide p Oᶜ (S \ I)) (hf : Within M x Ω S)
    (a : Admissible (M O) x Ω) (b : Admissible (M I).commutant x Ω) :
    Input M (S \ I) (O \ S) (M I) (M S) (M O) x Ω wide f ∧
    Input M (S \ I) (O \ S) (M O).commutant (M S).commutant (M I).commutant x Ω wide f := by
  obtain ⟨ml,mr⟩ := settings h t.base l hc
  have hx := (h.paid t hi ho hf).1
  exact ⟨input ml t hx a,input mr t (paid_opposite l.first l.last t.unit hx) b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
