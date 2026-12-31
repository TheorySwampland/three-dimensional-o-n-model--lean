module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Transfer

/-! Absolute continuity on the original angular observation set,
from the same assertion for nearby pairs on opposite sides of the
face. No sign condition on the stress column enters this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter MeasureTheory StatisticalMechanics
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Wall.Separation.Patch (Reading Valid normalizedLaw mass_positive)
open Wall.Separation.Patch (Dominates)
open Critical Uniqueness
open Stress.Fixed renaming Observable → Probe
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Axial (far conjugate)
open scoped Topology

local notation "Idx" => ℕ × ℕ
variable {Γ : Type*} [AddCommGroup Γ] {U : Ultrafilter ℕ} {L : Ultrafilter Idx}
    {u : ℕ → ℕ} {t e a b : ℝ} {m : ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Sector P Γ} {A : Frame P (U : Filter ℕ)} {G : Delete.Exterior.Motion P}
    {D : Label Γ → Requirement P (U : Filter ℕ) u} {k : Label Γ}
    {Y : H.Family (Ratio.frame A G) D}


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {T : Fin 3 → ℕ → Probe} {C : ℝ}

theorem lift (h : Realizes ν S p u Q) (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ))
    (hu : (U : Filter ℕ) ≤ atTop) (hc : Contour (line L) (u ∘ index) T C)
    (hf : Fields Y) (k : Label Γ) :
    Pass.Lift h Y k L := by
  intro t w s f m hr hm O ho μ e he hmove
  have ht := f.pos
  have hn := h.strict.tendsto_atTop.mono_left hu
  obtain ⟨hx,hy⟩ := prices Y k hn
  refine Dominates.of_limits (mesh_top hl hu) ?_
  intro V hV W hv hd hz
  have heq : V = L := Ultrafilter.eq_of_le hV
  subst V
  have hstart : ∀ a ∈ Set.Ioo t (t + min e t), ∀ b ∈ Set.Ioo (t - min e t) t,
      Tendsto (pair W (top Y k) (base Y k)
        (high u (far m) b a ∘ Prod.snd) (bottom u a b ∘ Prod.snd)) (L : Filter Idx) (𝓝 0) := by
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
    have h₁ := min_le_left e t
    have h₂ := min_le_right e t
    exact moved_zero (t := t) hr hf hn hl (by linarith) (hb'.trans ha) (by linarith) W
      ((hmove (a-t) ⟨by linarith,by linarith⟩ (t-b) ⟨by linarith,by linarith⟩).transfer hv hd hz)
  have hzero := transfer hl hu h hc ht f.width (lt_min he ht) (min_le_right e t)
    (show t < far m by linarith) ho hv hd hx hy hstart
  have hlim := hzero.const_mul (weight H k m)
  rw [mul_zero] at hlim
  exact hlim.congr' ((original hr hl W).mono fun _ h' => h'.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
