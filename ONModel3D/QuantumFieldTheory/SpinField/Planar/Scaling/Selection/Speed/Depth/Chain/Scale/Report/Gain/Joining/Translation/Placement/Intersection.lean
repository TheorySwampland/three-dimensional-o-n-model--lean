module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Pixel

/-! Check that the same-point test on a spherical cap detects unique child coordinates and hence disjoint pixels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ} {j : Fin (s.count m)}
    {v w : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))}
    {q n : ℕ} {L : Finset Index} {y y' : Site} {a : Spacing}

theorem site_injective {p p' : Point 2} (hp : p ∈ probeBall probe) (hp' : p' ∈ probeBall probe)
    (he : s.site m i probe p = s.site m i probe p') : p = p' := by
  have hh := congrArg embed he
  rw [s.site_embed m i probe hp,s.site_embed m i probe hp'] at hh
  have hx := chart_inj _ hh
  exact smul_right_injective (Point 2) (s.pitch m probe).property.ne' (add_right_cancel hx)

theorem At.hit (h : At s m i d z Δ v) {u : Index} (hx : v.image u x ≠ 0) :
    ∃ p ∈ probeBall probe, x = d.val • (s.site m i probe p - z) ∧ u.val p ≠ 0 := by
  obtain ⟨p,hp,rfl⟩ := h.2.2 u (subset_tsupport _ hx)
  have he := probe_support u hp
  refine ⟨p,he,rfl,fun hh => hx ?_⟩
  rw [h.2.1 u p he,tests,hh,smul_zero]

theorem At.reflects (h : At s m i d z Δ v) : Reflects v.image := by
  intro A B p ha hb
  obtain ⟨t,ht,he,ha⟩ := h.hit ha
  obtain ⟨t',ht',he',hb⟩ := h.hit hb
  have hh := sub_left_inj.mp (smul_right_injective (Point 2) d.property.ne' (he.symm.trans he'))
  obtain rfl := site_injective ht ht' hh
  exact ⟨t,ha,hb⟩

theorem At.cap (h : At s m i d z Δ v) (hx : x ∈ region q n y v.image L) :
    ∃ p ∈ s.cap m i, x = d.val • (p-z) := by
  obtain ⟨u,_,hu⟩ := hx
  obtain ⟨p,hp,he,_⟩ := h.hit hu
  exact ⟨_,s.site_cap m i probe hp,he⟩

theorem At.distinct (h : At s m i d z Δ v) (h' : At s m j d z Δ w) (hne : i ≠ j) :
    Disjoint (points q n y v.image L a) (points q n y' w.image L a) := by
  refine Set.disjoint_left.mpr fun ξ h₁ h₂ => ?_
  obtain ⟨p,hp,he⟩ := h.cap h₁
  obtain ⟨p',hp',he'⟩ := h'.cap h₂
  obtain rfl := sub_left_inj.mp (smul_right_injective (Point 2) d.property.ne' (he.symm.trans he'))
  exact Set.disjoint_left.mp (s.cap_separate m hne) hp hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
