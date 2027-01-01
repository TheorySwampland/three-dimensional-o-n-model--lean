module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Chosen

/-! Reinsert every inverse slot into the same polynomial as the
ordinary words. Its exact value is the corresponding gate of the
target realization. The charge is paid once per gate occurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε K M β : ℝ} {a : ℕ → ℝ} {B D : ℕ}
    {U : Supply F a B} {V : GatesAt F a B} {q : Label F.size a B}
    {X : Type} {p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction}
    {y : ℕ → X} {Z : ℕ → Table.Map F.Tone}

def completed (b : Book κ) (U : Supply F a B) (V : GatesAt F a B) (M : ℝ)
    (q : Label F.size a B) : Slot q.tone → Graph.Slot
  | .inl w => U q w
  | .inr (i,n,x,y) =>
    ((wall b q.tone i n).template (U q) (Matrix.of fun r s => V q (i,n,r,s))).slot M x y

set_option maxHeartbeats 1000000 in
theorem Chosen.complete (h : Chosen b p y Z β ε K D U V q)
    (hv : Valid b q.tone ε (depth a D q.time)) (hK : 1 ≤ K) (hM : 0 < M) :
    (code b q.tone).finish PowerSeries.C (fun j => (completed b U V M q j).series) =
      Short.read b.unit b.base b.left b.right p q.time (depth a D q.time) q.tone (y q.time) ∧
    (assemble b.base b.inner b.outer β q.tone (completed b U V M q)).target = Z q.time q.tone ∧
    ∀ i, ∀ j ∈ (code b q.tone).factors i,
      Graph.Charge (completed b U V M q j) (max K (2*M)) (Cut.length j) := by
  obtain ⟨r,hz,hg,hf,ha,hc⟩ := h
  have he : (fun j => (completed b U V M q j).series) =
      fill b q.tone (probe b p q.time (depth a D q.time) q.tone (y q.time)) := by
    funext z
    rcases z with w | ⟨i,n,x,y'⟩
    · exact hf w
    change Arm.inverse ((wall b q.tone i n).matrix PowerSeries.C (fun w => (U q w).series)) x y' = _
    rw [funext hf]
    rfl
  have ht : (fun j => (completed b U V M q j).actual) = assign r.point r.gate := by
    funext z
    rcases z with w | ⟨i,n,x,y'⟩
    · exact ha w
    change V q (i,n,x,y') = r.gate (i,n,x,y')
    rw [hg]
  refine ⟨?_,?_,?_⟩
  · rw [he,← fill_eq]
    rfl
  · rw [assemble,Cut.Program.target,ht,hz]
    rfl
  intro i z hz'
  rcases z with w | ⟨i',n,x,y'⟩
  · have hd := (hc w (hv _ _ hz')).2
    exact ⟨hd.positive,hd.nonnegative,hd.weight.trans
      (pow_le_pow_left₀ (zero_le_one.trans hK) (le_max_left ..) _)⟩
  exact Graph.inverse_charge _ x y' hM (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
