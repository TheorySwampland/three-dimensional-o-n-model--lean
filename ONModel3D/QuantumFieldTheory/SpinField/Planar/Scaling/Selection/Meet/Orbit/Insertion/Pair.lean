module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Residual

/-! Identify the true finite reverse step, on the joint law of two
successive stationary layers, with conditioning on the coarse word.
Both marginals are the original letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Stress.Fixed.Gap.Report (Test)

abbrev paired (hc : Mixing.Interior K) (q : Letters A) :=
  Tree.pair (Terminal.rule hc) q.toMeasure

abbrev windowInfo (A : Type) [MeasurableSpace A] (n : ℕ) :
    MeasurableSpace ((Site → A) × (Site → A)) :=
  MeasurableSpace.comap (Tree.word n Prod.snd) inferInstance

omit [Nonempty A] in
theorem first (hc : Mixing.Interior K) (q : Letters A) :
    MeasurePreserving Prod.fst (paired hc q) q.toMeasure :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

omit [Nonempty A] in
theorem second (hc : Mixing.Interior K) (hk : K.push q = q) :
    MeasurePreserving Prod.snd (paired hc q) q.toMeasure :=
  ⟨measurable_snd,(Terminal.output hc hk).eq⟩

theorem Supported.word {V : Finset Site} {f : regular hk} (hf : Supported V f) :
    ∃ a : (↥V → A) → ℝ, ⇑f.val =ᵐ[q.toMeasure] a ∘ V.restrict := by
  let a := fun x => (source hk).average V x f.val
  have he : f.val = (Hilbert.tests q).expand V a := by
    exact hf.symm.trans ((source hk).localize_apply V f.val)
  exact ⟨a,(congrArg (fun g : Hilbert q => ⇑g) he).eventuallyEq.trans
    (Terminal.evaluate_word q V a)⟩

theorem finite_ae (hc : Mixing.Interior K) (e : Estimates hk) (n : ℕ)
    {f : regular hk} {a : Word A k → ℝ}
    (hf : ⇑f.val =ᵐ[q.toMeasure] a ∘ Recovery.Layer.Band.window (box k)) :
    ⇑(finite_step e (box n) f).val ∘ Prod.snd =ᵐ[paired hc q]
      (paired hc q)[⇑f.val ∘ Prod.fst | windowInfo A n] := by
  let G (i : ℕ) : (Site → A) → ℝ := (step hk ^ i) f.val
  have hg : G 0 =ᵐ[q.toMeasure] a ∘ Recovery.Layer.Band.window (box k) := hf
  have hp : Tree.Predicts (Terminal.rule hc) q.toMeasure q.toMeasure a (step hk f.val) := by
    have h := Tree.stationary (G := G) (Terminal.iterates hc hk f.val) hg 0
    simpa only [G,pow_one,Nat.zero_add] using! h
  obtain ⟨B,hB⟩ := (Set.finite_range (fun x => |a x|)).bddAbove
  have ha : Test a B := ⟨measurable_of_finite _,fun x => hB (Set.mem_range_self x)⟩
  have hh := hp.project (Terminal.output hc hk) ha ((Lp.memLp _).integrable (by norm_num))
    (Terminal.restrict_le (A := A) (box n))
  rw [MeasurableSpace.comap_comp] at hh
  have hs : (finite_step e (box n) f).val =
      (source hk).localize (box n) (step hk f.val) :=
    (Reverse.project (source hk) hk (box n) f.val).symm
  rw [hs]
  refine ((second hc hk).quasiMeasurePreserving.ae_eq_comp
    (Terminal.localize_ae hk (box n) (step hk f.val))).trans (hh.trans ?_)
  exact condExp_congr_ae ((first hc q).quasiMeasurePreserving.ae_eq_comp hf.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
