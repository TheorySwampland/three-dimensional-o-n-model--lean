module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Origin

/-! The ordinary-word formula for the same table that prices the graph masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Mass ValidLocal price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hvu : v ≤ u) (hv : v < 1/2)
    (θ : Wide) (o : F.Tables)
open Letter.Period.Magnetic.Initial (Layout Good Polynomial Reads)
open Letter.Period.Magnetic.Initial.Window (encoded integrate block compact)
open Letter.Period.Magnetic.Initial.Place (Valid)
open QFTInfra.Foundation (Point Config)
open Metric (closedBall)
variable {q d : ℝ} (g : Layout F u q) (p : Polynomial q)
    {K : Interaction.Kernel 2}

def Ordinary (K : Interaction.Kernel 2) (d : ℝ) :=
  ∀ w, Valid F w → Plain w → Flow.value F.cost F.period_pos o θ.width w =
    Mobius.Table.value K (encoded d w)

theorem ordinary [Fintype κ] {b : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)} {o' : F.Tables} (hf : Fit F)
    (ha : Mark.Agrees J K d)
    (ht : b.Printed J D F (Flow.value F.cost F.period_pos o' θ.width))
    (he : ∀ w, Plain w → Flow.value F.cost F.period_pos o θ.width w =
      Flow.value F.cost F.period_pos o' θ.width w) :
    Ordinary θ o K d := by
  intro w hw hp
  have hm : Mark.word ℝ w ∈ Mark.inside ℝ :=
    Submodule.subset_span ⟨_,Mark.plain_interior hf hw.1 hp,rfl⟩
  rw [he _ hp,b.state_eq J D ht hw.1 hw.2,b.plain J D hf hw.1 hp,ha _ hm]
  rfl

theorem encode (x : Config 2 p.n) :
    encoded d (g.family p.color x) =
      (∏ i, (g.unitAt x i).val^d) • Mobius.Table.monic p.color x :=
  Letter.Period.Magnetic.Short.Free.encode_monic d _

theorem join_ordinary (ho : Ordinary θ o K d) (x : Config 2 p.n)
    (hx : Good q x) (hc : Clear F v (g.diagram p.color x).val) (w : Slot.Local F v)
    (hw : Plain w.val) :
    Visit.test θ o g.protect hv (g.diagram p.color x).val (Slot.point θ w) =
      (∏ i, (g.unitAt x i).val^d) *
        Mobius.Table.value K (encoded d w.val * Mobius.Table.monic p.color x) := by
  have hv' := (exterior hc).join g.protect w
  have hp : Plain (g.diagram p.color x).val := by rw [g.diagram_val _ hx]; exact fun _ => rfl
  rw [Visit.test,Slot.pairing_point,F.put_slice,ho _ hv' (hp.join hw)]
  rw [g.diagram_val _ hx,encoded,Mark.word_join,map_mul]
  change Mobius.Table.value K (encoded d (g.family p.color x) * encoded d w.val) = _
  rw [encode,mul_comm, mul_smul_comm,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
