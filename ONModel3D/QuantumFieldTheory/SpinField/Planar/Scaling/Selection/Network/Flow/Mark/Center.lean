module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Replacement

/-! Changing the radius of the central magnetic leg is a linear identity in the exterior reading. It persists after opening any older cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Letter.Period.Magnetic Germ Slot
open Critical (Spacing)

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ Δ : ℝ} {η : Wide} {o : F.Tables}
    {x : (ι → ℝ) → Table.Map F.Tone} {t : Trace ι J}

/-- The change of unit at the center, first on ordinary exterior words. -/
def Center (L : Space J →ₗ[J] J) (τ : Spacing) (b : J) : Prop :=
  ∀ O : Family, Exterior O → ∀ i,
    b * moment L (join O (leaf ((0,τ),i))) = moment L (join O (leaf (Frame.unit,i)))

omit [Algebra ℝ J] in
theorem Center.expanded {L : Space J →ₗ[J] J} {τ : Spacing} {b : J}
    (g : Center L τ b) {V : Space J →ₗ[J] J} (hv : V ∈ outside L) (i : Fin 2) :
    b * V (word J (leaf ((0,τ),i))) = V (phi J i) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨O,hO,rfl⟩ := hy
    rw [phi,view_word,view_word]
    exact g O hO i
  | zero => rw [LinearMap.zero_apply,LinearMap.zero_apply,mul_zero]
  | add _ _ _ _ h₁ h₂ => rw [LinearMap.add_apply,LinearMap.add_apply,mul_add,h₁,h₂]
  | smul r _ _ hr =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,hr]

def centerWeight (o : F.Tables) (η : Wide) (x : (ι → ℝ) → Table.Map F.Tone) (z : ι → ℝ) :=
  F.ends.unit.val ^ (-dimension o η (x z))

theorem center_analytic (s : Gauge o η Δ) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o η.width) : AnalyticAt ℝ (centerWeight o η x) 0 := by
  have hg := s.dimension_analytic.comp_of_eq hx hx₀
  unfold centerWeight
  simp only [Real.rpow_def_of_pos F.ends.unit.property]
  have hc : AnalyticAt ℝ (fun _ : ι → ℝ => Real.log F.ends.unit.val) 0 := analyticAt_const
  exact (hc.mul hg.neg).rexp'

variable {L : Space J →ₗ[J] J} {V : Space J →ₗ[J] J} {U : Local F u → Space J}
    {b : Chain κ J (Space J)} {O : Family}

theorem center_read (h : Room F u η γ) (p : Placement F u)
    (s : Gauge o η Δ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (g : Center L F.ends.unit (t.take (centerWeight o η x)))
    (hv : V ∈ outside L) (hp : Pairing b (t.diagram o η x) U O V)
    (hu : ∀ i, U (h.centerLeg p i) = word J (h.centerLeg p i).val) (i : Fin 2) :
    t.take (fun z => observe h o x O z (h.phi p o i (x z))) = V (phi J i) := by
  have he := hp (h.centerLeg p i) 0
  rw [hu] at he
  simp only [Room.phi,map_smul,smul_eq_mul,observe,pairing_point]
  change t.take (fun z => centerWeight o η x z * datum o η x (join O (h.centerLeg p i).val) z) = _
  rw [t.mul (center_analytic s hx hx₀) (datum_analytic o η hx
    (join O (h.centerLeg p i).val))]
  exact (congrArg (t.take (centerWeight o η x) * ·) he).trans (g.expanded hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
