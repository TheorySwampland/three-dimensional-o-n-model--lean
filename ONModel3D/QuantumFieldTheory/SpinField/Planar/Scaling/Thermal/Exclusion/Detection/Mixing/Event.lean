module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Insertion

/-! Simultaneous projection of a joint event and both of its
marginals. The same two wall functions are used in all three
integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample)
open Wall (Observable Pair rim vacuum)

variable {p : Pair} {D : Finset Site} {E F : Set Sample} {ε : ℝ}

theorem Internal.test {A : Finset Site} (h : Internal A E) :
    Test (A : Set Site) h.read :=
  ⟨h.read.continuous.measurable,h.depends,h.mem⟩

theorem Internal.outside (h : Internal D F) (hd : Disjoint D p.D) :
    Test (p.D : Set Site)ᶜ h.read :=
  ⟨h.test.measurable,h.depends.mono (fun _ hx => Finset.disjoint_left.mp hd hx),h.mem⟩

theorem marginals (hE : Internal p.A E) (hF : Internal D F) (hd : Disjoint D p.D) :
    ∃ a b, Test (rim p.A : Set Site) a ∧ Test (rim p.D : Set Site) b ∧
      (source p).real E = value p a ∧ (source p).real F = value p b ∧
      (source p).real (E ∩ F) = value p (a*b) := by
  let f := hE.read
  let g := hF.read
  have hf := hE.test
  have hg := hF.outside hd
  obtain ⟨a,ha,hea⟩ := left_ratio p f hf
  obtain ⟨b,hb,heb⟩ := right_ratio p g hg
  refine ⟨a,b,ha,hb,?_,?_,?_⟩
  · rw [source_real p hE.local.measurable]
    refine Eq.trans ?_ ((left p f hf).total.symm.trans ?_)
    · refine integral_congr_ae (.of_forall fun σ => ?_)
      change p.X σ * p.Y σ * f σ = (p.X σ * f σ) * p.Y σ
      ring
    · refine integral_congr_ae (hea.mono fun σ he => ?_)
      change (left p f hf).front σ * p.back σ = (p.front σ * p.back σ) * a σ
      rw [he]
      ring
  · rw [source_real p hF.local.measurable]
    refine Eq.trans ?_ ((right p g hg).total.symm.trans ?_)
    · refine integral_congr_ae (.of_forall fun σ => ?_)
      change p.X σ * p.Y σ * g σ = p.X σ * (p.Y σ * g σ)
      ring
    · refine integral_congr_ae (heb.mono fun σ he => ?_)
      change p.front σ * (right p g hg).back σ = (p.front σ * p.back σ) * b σ
      rw [he]
      ring
  · have hdis : Disjoint (p.A : Set Site) (D : Set Site) :=
      Set.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp hd hy (p.nested (subset_neighborhood p.A hx))
    rw [source_inter p hE.local hF.local hdis]
    refine Eq.trans ?_ ((right (left p f hf) g hg).total.symm.trans ?_)
    · refine integral_congr_ae (.of_forall fun σ => ?_)
      change p.X σ * p.Y σ * (f σ * g σ) = (p.X σ * f σ) * (p.Y σ * g σ)
      ring
    · apply integral_congr_ae
      filter_upwards [hea,heb] with σ h₁ h₂
      change (left p f hf).front σ * (right p g hg).back σ =
        (p.front σ * p.back σ) * (a σ * b σ)
      rw [h₁,h₂]
      ring

theorem Bound.events (h : Bound p ε) (hE : Internal p.A E) (hF : Internal D F)
    (hd : Disjoint D p.D) :
    (source p).real (E ∩ F) ≤ (source p).real E * (source p).real F + ε := by
  obtain ⟨a,b,ha,hb,h₁,h₂,h₃⟩ := marginals hE hF hd
  rw [h₁,h₂,h₃]
  exact h a b ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
