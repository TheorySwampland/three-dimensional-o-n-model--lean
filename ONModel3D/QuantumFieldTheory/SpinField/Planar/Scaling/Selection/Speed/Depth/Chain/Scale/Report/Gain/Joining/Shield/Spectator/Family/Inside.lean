module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Inside

/-! The common marked sampling map on the smaller frame lifts through the exact endpoint correction on the larger frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F G : Frame κ} {T : Tuning κ} {c r u K : ℝ}
    {o : F.Tables} {g : G.Tables} {a : Wide}
    {x : B → Table.Map F.Tone} {y : B → Table.Map G.Tone}
    (e : ∀ w : B, Local.Repricing F G c a o g
      (fun t : ℝ => x (t • w)) (fun t : ℝ => y (t • w)))
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)

open Transfer.RealArc (localKernel shellKernel)
open Seam (Represents)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)

variable [Nonempty κ] (J : Grade.Gain F o) {ξ : B → Table.Map F.Tone}
    (hf : Fit F) (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice J.sheet a.width)

include h₀ hξ in
theorem high (δ : V → B) (j : Fin F.ends.count) (k : Fin d) :
    Across δ (fun i => Seam.high J Z j k hf a (fun t : ℝ => ξ (t • δ i))) := by
  let A := fun w => (Seam.side J Z j hf).map (F.put J.sheet a.width (ξ w))
  have hA : AnalyticAt ℝ A 0 := (Seam.side J Z j hf).analytic.comp_of_eq
    ((Slot.put_analytic J.sheet a _).comp hξ) (by rw [h₀,F.put_slice])
  exact (Across.line δ hA).linear (Seam.observation J k a)

include hf h₀ hξ in
theorem inside (hs : Contact.Setup G T u) (b : Pair G)
    (h₁ : G.ratio = F.ratio) (h₂ : J.a * F.cost ≤ G.cost) (h₃ : G.protect = F.protect)
    (δ : V → B) (j : Fin F.ends.count) (k : Fin d) :
    Realizes δ G u r a J.a (fun i => Seam.Actual.inside Z a
      (J.down ∘ (fun t : ℝ => ξ (t • δ i))) j k b) := by
  let U := Seam.correct G (mul_pos (one_pos.trans_le J.one) F.cost_pos) h₂
  let A := fun i => Seam.high J Z j k hf a (fun t : ℝ => ξ (t • δ i))
  let Y := fun i t => U (A i t)
  have hi (i t) : Seam.Invariant (Y i t) := fun _ _ _ _ => rfl
  refine ⟨fun i t => Seam.combine G b true a J.a (Y i t) (Seam.observe G b),
    combine G b true a J.a ((high Z J hf hξ h₀ δ j k).linear U) Across.fixed,
    fun i t => Seam.product_law hs (hi i t) (Seam.observe_normal G b) (Seam.observe_law hs b)
      true J.a,fun i => ?_⟩
  unfold Represents
  filter_upwards [Seam.funded_read J Z hf j k (along_analytic hξ (δ i)) (along_zero h₀ (δ i))
    h₁ h₂ h₃] with t ht X p hw hm ha f W hW
  exact Seam.combine_exact (j := true) hs.fit hw hm hs.small ha (ht p hw.1 hm b)
    (Seam.observe_read hs.fit hs.templates hw hm b hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
