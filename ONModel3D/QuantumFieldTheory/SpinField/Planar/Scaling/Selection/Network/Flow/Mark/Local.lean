module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Real

/-! At the real law, compare the point masses to the finite expansions before applying local replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic Slot

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ Δ : ℝ} {η : Wide} {o : F.Tables} {k : ℕ}
local notation "x₀" => F.slice o η.width
local notation "basePoint" => (fun _ : Empty → ℝ => x₀)

set_option maxHeartbeats 1200000 in
theorem local_real (h : Room F u η γ) (p : Placement F u)
    (s : SpectralWindow o η Δ γ) (I : Fin 2 → Atom Empty F u) (O : Family) (c : Fin 2)
    {L : Space ℝ →ₗ[ℝ] ℝ} {A : Module.End ℝ (κ → ℝ)} {ha : ∀ y, gram F L (A y) = y}
    {U : Local F u → Space ℝ} {P : Fin 2 → Space ℝ →ₗ[ℝ] ℝ} {V : Space ℝ →ₗ[ℝ] ℝ}
    {N : Tuning κ} (hp : F.Paid N F.bound)
    (hb : Balanced L)
    (t : Short.Leading (moment L) F.ratio γ (factor o η x₀)⁻¹)
    (hi : Color L F.ratio P (fun i => (I i).openState Trace.base U) ((factor o η x₀)^(2*k)))
    (hc : Center L F.ends.unit (F.ends.unit.val ^ (-dimension o η x₀)))
    (hu : ∀ i, U (h.centerLeg p i) = word ℝ (h.centerLeg p i).val)
    (hP : ∀ i, Linked L p (panel F L A ha) (Trace.base.diagram o η basePoint) U
      (Room.far F k i) (P i))
    (hv : V ∈ outside L)
    (g : Linked L p (panel F L A ha) (Trace.base.diagram o η basePoint) U O V) :
    h.RealReads p o k (fun i => (I i).input η 0) (observe h o basePoint O 0) c
      (fun n => V ((radial ℝ F.ratio^n) ((I c).openState Trace.base U))) := by
  have he (i) : (fun _ : Empty → ℝ => (I i).input η 0) = (I i).input η :=
    funext fun z => congrArg ((I i).input η) (Subsingleton.elim 0 z)
  refine real_reads h p s _ _ _ (panel_radial L h.fit A ha) hi hb t
    (fun i => ?_) hv ?_ ?_
  · rw [← Trace.base_extract,Room.ordinary,he]
    exact (I i).record h p o Trace.base hp (x := basePoint) analyticAt_const rfl _ (hP i)
  · rw [← Trace.base_extract,Room.ordinary,he]
    exact (I c).record h p o Trace.base hp (x := basePoint) analyticAt_const rfl _ g
  exact center_read (t := Trace.base) (x := basePoint) h p s.gauge analyticAt_const rfl hc hv
    g.observation hu c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
