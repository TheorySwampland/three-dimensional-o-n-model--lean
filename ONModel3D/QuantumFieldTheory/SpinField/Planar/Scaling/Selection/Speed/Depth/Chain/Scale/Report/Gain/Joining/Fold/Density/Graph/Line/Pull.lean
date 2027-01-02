module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
import Mathlib.Tactic.Ring

/-! Read one component at each shell and change its normalization by a uniformly bounded factor. The two time charges do not change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

variable {K H : Table.Map F.Tone → Table.Map (P × ℕ)}
    {T U : Trace X P}

variable {f : Q × ℕ → P} {m : Q × ℕ → ℝ} {C : ℝ}

def pull (hf : Measurable f) (hm : Measurable m) (hC : 0 ≤ C) (h : ∀ p, |m p| ≤ C) :
    Table.Map (P × ℕ) →L[ℝ] Table.Map (Q × ℕ) :=
  Flow.pullback (fun p => (f p,p.2)) (hf.prodMk measurable_snd) m hm hC h

def moved (hf : Measurable f) (hm : Measurable m) (hC : 0 ≤ C) (h : ∀ p, |m p| ≤ C) :
    Table.Map (Index P) →L[ℝ] Table.Map (Index Q) :=
  Flow.pullback (fun p => (p.1,f p.2,p.2.2)) (measurable_fst.prodMk
    ((hf.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
      (fun p => m p.2) (hm.comp measurable_snd) hC (fun p => h p.2)

theorem Record.pull (h₁ : Record l w v q K T) (hw : PositiveScale l w)
    (hf : Measurable f) (hm : Measurable m) (hC : 0 ≤ C) (h : ∀ p, |m p| ≤ C) :
    Record l w v q (fun z => Line.pull hf hm hC h (K z))
      (fun s n x a p j => PowerSeries.C (m (p,j)) * T s n x a (f (p,j)) j) := by
  intro ρ σ hρ hσ
  obtain ⟨A,B,hA,hB,hmod,hr⟩ := h₁ hρ hσ
  let L := moved hf hm hC h
  refine ⟨_,_,bounded_linear L hA,writes (linear L hB) ?_,read_modulo L hw hmod,?_⟩
  · intro z
    refine Table.ext fun ⟨a,p,j⟩ => ?_
    change m (p,j) * (fee ρ σ a j * K z (f (p,j),j)) =
      fee ρ σ a j * (m (p,j) * K z (f (p,j),j))
    exact mul_left_comm ..
  intro D
  filter_upwards [hr D] with s hs n i hi x a p j ha hj
  change m (p,j) * A s i (fun _ => x) (a,f (p,j),j) = _
  refine (congrArg (m (p,j) * ·) (hs n i hi x a (f (p,j)) j ha hj)).trans ?_
  rw [PowerSeries.coeff_C_mul,mul_left_comm]

theorem Record.select (h₁ : Record l w v q K T) (hw : PositiveScale l w)
    (hf : Measurable f) (Z : Table.Map F.Tone → Table.Map (Q × ℕ))
    (hz : ∀ z p j, Z z (p,j) = K z (f (p,j),j)) :
    Record l w v q Z (fun s n x a p j => T s n x a (f (p,j)) j) := by
  refine Record.congr (Record.pull h₁ hw hf (m := fun _ => 1) measurable_const zero_le_one
    (fun _ => (abs_one (α := ℝ)).le)) ?_ ?_
  · intro z
    refine Table.ext fun ⟨p,j⟩ => ?_
    exact (one_mul _).trans (hz z p j).symm
  intro s n x a p j
  rw [map_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
