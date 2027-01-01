module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.OrbitPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Amplitude

/-! Evaluate an invariant magnetic polynomial on arbitrary unordered
families of nodes. This keeps track of the signs of the new arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column

open Finset
open scoped Classical

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Slot (Local Mass price)

variable {κ : Type} {F : Frame κ} {u : ℝ} {η : Wide} {g : Group3}

open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Acceleration.Start.Local (amplitude amplitude_apply)
open Experiment.Price (action_plain plain_turn)

def readNodes (v : Finset Item → ℝ) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  functional fun w => v (w.toFinset.image Sum.inl)

theorem read_word (v : Finset Item → ℝ) {w : Flow.Family} (h : Plain w) :
    readNodes v (Mark.word ℝ w) = v (nodes w) := by
  rw [readNodes,Mark.word,functional_finset,content h]
  rfl

theorem by_amplitude [Fintype κ] (b : κ → ℝ) (v : Fin F.ends.count → ℝ) :
    (∑ j, b j * ∑ i, F.ends.right j i * v i) = ∑ i, amplitude F b i * v i := by
  simp only [amplitude_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem read_fixed [Fintype κ] {b : κ → ℝ} (hb : Experiment.Price.Fixed F b)
    (g : Group3) (v : Finset Item → ℝ) :
    (∑ i, amplitude F b i * (polarity g.2 (F.lowWord i) *
      v ((nodes (F.lowWord i)).image (Cube.item g)))) =
      ∑ i, amplitude F b i * v (nodes (F.lowWord i)) := by
  have he := congrArg (readNodes v) (hb g)
  simp only [Mark.fill_apply,Mark.column,map_sum,map_smul,Algebra.algebraMap_self,
    RingHom.id_apply,smul_eq_mul,action_plain g (F.lowWord_plain _),
    read_word v (plain_turn g (F.lowWord_plain _)),read_word v (F.lowWord_plain _),
    Cube.nodes] at he
  rw [← by_amplitude,← by_amplitude]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column
end
