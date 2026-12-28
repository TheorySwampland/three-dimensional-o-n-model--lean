module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record
import Mathlib.Probability.Martingale.Convergence

/-! The two magnetic records generate the joint observation modulo
null sets. Their finite prefixes give a common martingale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Cell (read Row)
open scoped Topology

variable {μ : FieldLaw 2} {U V : Set (Point 2)} {b c : ℕ → Cut} {X : Field 2 → ℝ}

/-- Keep the two finite records separate so that the first factor can
later be taken outside the conditional expectation. -/
def pair (b c : ℕ → Cut) (j : ℕ) (ω : Field 2) := (read b j ω, read c j ω)

def joint (b c : ℕ → Cut) : Filtration ℕ (inferInstance : MeasurableSpace (Field 2)) where
  seq j := MeasurableSpace.comap (pair b c j) inferInstance
  mono' := by
    intro j k hjk
    let trim (r : Row k) : Row j := fun i => r (Fin.castLE hjk i)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (Prod.map trim trim)
      (measurable_of_finite _) rfl
  le' j := ((Cell.measurable_read b j).prodMk (Cell.measurable_read c j)).comap_le

@[instance_reducible] def stream (b c : ℕ → Cut) := ⨆ j, joint b c j

theorem local_read (hd : Block.Generates U μ b) (j : ℕ) :
    Measurable[info U] (read b j) :=
  (show Measurable[Strong.Record.filtration b j] (read b j) from comap_measurable _).mono
    ((le_iSup (fun i => Strong.Record.filtration b i) j).trans
      ((Strong.Record.information b).le.trans (Block.Magnetic.bits_le hd))) le_rfl

theorem stream_le (hb : Block.Generates U μ b) (hc : Block.Generates V μ c) :
    stream b c ≤ info U ⊔ info V := by
  refine iSup_le fun j => ?_
  exact (((local_read hb j).mono le_sup_left le_rfl).prodMk
    ((local_read hc j).mono le_sup_right le_rfl)).comap_le

theorem le_stream (hb : Block.Generates U μ b) (hc : Block.Generates V μ c) :
    info U ⊔ info V ≤ eventuallyMeasurableSpace (stream b c) (ae μ.toMeasure) := by
  have h {d : ℕ → Cut} {D : Set (Point 2)} (hd : Block.Generates D μ d)
      (hf : ∀ j, Strong.Record.filtration d j ≤ joint b c j) :
      info D ≤ eventuallyMeasurableSpace (stream b c) (ae μ.toMeasure) := by
    have ht : MeasurableSpace.comap (bits d) inferInstance ≤ stream b c := by
      rw [← Strong.Record.information]
      exact iSup_mono hf
    intro s hs
    obtain ⟨t,ht',he⟩ := Block.Magnetic.info_le_bits hd _ hs
    exact ⟨t,ht _ ht',he⟩
  refine sup_le (h hb fun j => ?_) (h hc fun j => ?_)
  · exact MeasurableSpace.comap_le_comap_of_eq_comp
      (Prod.fst : Row j × Row j → Row j) measurable_fst rfl
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (Prod.snd : Row j × Row j → Row j) measurable_snd rfl

theorem conditional (hb : Block.Generates U μ b) (hc : Block.Generates V μ c)
    (hX : Integrable X μ.toMeasure) :
    μ.toMeasure[X | stream b c] =ᵐ[μ.toMeasure] μ.toMeasure[X | info U ⊔ info V] := by
  have hi := sup_le (info_le U) (info_le V)
  refine ae_eq_condExp_of_forall_setIntegral_eq hi hX
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono (stream_le hb hc)).aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,he⟩ := le_stream hb hc _ hs
  rw [setIntegral_congr_set he, setIntegral_congr_set (f := X) he]
  exact setIntegral_condExp ((stream_le hb hc).trans hi) hX ht

theorem converges (hb : Block.Generates U μ b) (hc : Block.Generates V μ c)
    (hm : ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info V] Y ∧ X =ᵐ[μ.toMeasure] Y)
    (hX : MemLp X 2 μ.toMeasure) :
    ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun j => (μ.toMeasure[X | joint b c j]) ω)
      atTop (𝓝 (X ω)) := by
  obtain ⟨Y,hY,he⟩ := hm
  have hi := hX.integrable one_le_two
  have h := (conditional hb hc hi).trans (condExp_congr_ae (m := info U ⊔ info V) he)
  rw [condExp_of_stronglyMeasurable (sup_le (info_le U) (info_le V))
    hY.stronglyMeasurable (hi.congr he)] at h
  filter_upwards [tendsto_ae_condExp (μ := μ.toMeasure) (ℱ := joint b c) X, h.trans he.symm]
    with ω hω hω'
  rw [← hω']
  exact hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
