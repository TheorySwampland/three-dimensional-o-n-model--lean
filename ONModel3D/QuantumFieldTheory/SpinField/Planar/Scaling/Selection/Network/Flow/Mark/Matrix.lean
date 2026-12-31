module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Entry

/-! The sampled bridge gives the Gram entry in degree zero and the transfer matrix at every positive degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

variable (a : Atom ι F u) (h : Room F u η γ) (p : Placement F u)
    (o : F.Tables)

open Filter
open scoped Topology

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (t : Trace ι J) {N : Tuning κ} (hp : F.Paid N F.bound)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width) (O : Family)
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {hd : ∀ y, gram F L (D y) = y}

namespace Atom

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
include hx in
theorem bridge_analytic (n : ℕ) (i j : κ) :
    AnalyticAt ℝ (fun z => Slot.bridge o η (x z) n i j) 0 := by
  unfold Slot.bridge
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (datum_analytic o η hx _)

include hp hx hx₀

theorem gram_entry (hb : Bridge F L (panel F L D hd) (t.diagram o η x)) (i j : κ) :
    (t.extract (a.loop h p o x O)).gram (Pi.single j 1) i =
      (panel F L D hd).gram (Pi.single j 1) i := by
  have he := h.display_entries o p (a.input η) (observe h o x O) hp hx hx₀
  simp only [Trace.extract,Trace.matrix_single]
  refine (t.congr (g := fun z => Slot.bridge o η (x z) 0 i j) (he.mono fun _ hz =>
    (hz i j).1)).trans ?_
  exact (t.weighted_diagram o η hx (fun q : Fin F.ends.count × Fin F.ends.count =>
    F.ends.left i q.1 * F.ends.right j q.2) (fun q => F.bridge q.1 q.2 0)).trans
    (Bridge.entry F L hb i j 0).symm

theorem step_entry (hb : Bridge F L (panel F L D hd) (t.diagram o η x)) (n : ℕ) (i j : κ) :
    (t.extract (a.loop h p o x O)).step n (Pi.single j 1) i =
      (algebraMap ℝ J γ)^(n+1) * (panel F L D hd).step n (Pi.single j 1) i := by
  have he := h.display_entries o p (a.input η) (observe h o x O) hp hx hx₀
  simp only [Trace.extract,Trace.matrix_single]
  refine (t.congr (g := fun z => γ^(n+1)*Slot.bridge o η (x z) (n+1) i j)
    (he.mono fun _ hz => (hz i j).2 n)).trans ?_
  rw [t.const_mul _ (bridge_analytic o hx (n+1) i j),map_pow]
  exact congrArg (_ * ·) ((t.weighted_diagram o η hx
    (fun q : Fin F.ends.count × Fin F.ends.count => F.ends.left i q.1 * F.ends.right j q.2)
    (fun q => F.bridge q.1 q.2 (n+1))).trans (Bridge.entry F L hb i j (n+1)).symm)

end Atom

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
