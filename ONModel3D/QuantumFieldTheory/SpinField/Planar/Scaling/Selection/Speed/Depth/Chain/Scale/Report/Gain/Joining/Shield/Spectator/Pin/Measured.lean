module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Identify

/-! The same exterior density used by the pin law gives all compact moments of the measured old diagram, including its marked compensation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Diagram (Shape Data Branch Valid endpoints marks first)
open Network.Mobius.Table (Mesh Kit extent extent_pos)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window (integrate)
open Stress.Fixed.Construction.Trim (clip clip_bound)
open Stress.Shear.Net.Law (memLp_product)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {hν : IsFreeBoundaryState betaChi ν}
    {O : Set (Point 2)} {m : Mesh ν S p Q 1} {β : Block} {v : Field 2 → ℝ}
    {κ : Type} [Fintype κ] {k : Kit κ} {Δ A B D H q : ℝ} {s : Shape} {x : Data s}


open Letter.Period.Magnetic.Initial.Window (density)
open Network.Mobius.Table (value)
def markedValue (Q : FieldLaw 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (x : Data s) (c : ℝ)
    (t : Network.Mobius.Table) :=
  c * value (normalizedKernel Q) (Free.reading Q Δ k B x * t)

theorem measured (hS : IsRawField S) (hp : p ≠ 0)
    (h : Free.Estimate hν S p Q Δ k A B D H q) (hb : 0 < B) (hx : Valid A B x)
    (hv : Free.MeasuredAt hν m Δ k B D H q O x v) (ho : Free.Clear B x O)
    (hm : Collision.HasProducts (normalizedLaw Q)) (c : ℝ) :
    Reading (normalizedLaw Q) O (markedValue Q Δ k B x c) (fun ω => c * v ω) := by
  let M := D^endpoints s * H^marks s
  have hM : 0 ≤ M := (abs_nonneg _).trans (hv.2.1 0)
  refine ⟨fun a t => ?_,measurable_const.mul hv.1,fun n => ?_,fun b hc ht => ?_⟩
  · rw [markedValue,markedValue,mul_smul_comm,map_smul,smul_eq_mul,mul_comm a,mul_assoc]
  · refine MemLp.of_bound ((measurable_const.mul hv.1).pow_const n).aestronglyMeasurable
      ((|c| * M)^n) (.of_forall fun ω => ?_)
    rw [norm_pow,Real.norm_eq_abs,abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hv.2.1 ω) (abs_nonneg _)) _
  obtain ⟨e,he,he',ha⟩ := Mixed.away hb ho
  have hi := Mixed.mixed_integrable (m := m) hS hp (h.clean x hx) he he' ha hM
    (h.low x hx) hc ht
  have hv' := Mixed.identify hS hp h hb hx hv ho hm hc ht
  have heq : density b (markedValue Q Δ k B x c) =
      fun z => c * density b (fun t => value (normalizedKernel Q)
        (Free.reading Q Δ k B x * t)) z :=
    funext fun _ => mul_assoc _ _ _
  refine ⟨heq.symm ▸ hi.const_mul c,?_⟩
  rw [integrate,heq,integral_const_mul,← integrate,hv',← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
