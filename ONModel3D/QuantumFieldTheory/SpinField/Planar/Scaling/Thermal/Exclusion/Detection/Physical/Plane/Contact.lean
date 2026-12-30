module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Closing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Assemble

/-! At each sufficiently large dyadic separation every nonzero charge
uses the prescribed pair of translated insertions. The diagonal mass
tends to one, and each mixed pairing tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation
open scoped Classical Topology

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ}

def Ready (Y : H.Family C R) (k : Label Γ) (m : ℕ) : Prop :=
  ∀ a : Label Γ, Readout l N (P.bottom (H.charge a)) (Y a).K m
    (fun z => H.experiments Y k m z a.val)

theorem ready (hn : Tendsto N l atTop) (Y : H.Family C R) (k : Label Γ) :
    ∀ᶠ m in atTop, Ready Y k m := by
  filter_upwards [readout (Y k).inner (Y k).outer] with m hm a
  by_cases he : a.val = k.val
  · have : a = k := Subtype.ext he
    subst a
    simpa only [H.target] using hm
  simp only [Sector.experiments,lineup,ite_eq_right he,dite_eq_left a.property]
  exact sparse_readout hn _ _ _

theorem ordinary (Y : H.Family C R) (k : Label Γ) (m : ℕ) (z : ℕ × ι) :
    (H.experiments Y k m z 0).X = 1 ∧ (H.experiments Y k m z 0).Y = 1 := by
  simp [Sector.experiments,lineup,k.property.symm,trivialPair]

theorem field_mass (p : Pair) : ((fieldMeasure p).mass : ℝ) = ∫ σ, p.X σ * p.Y σ ∂vacuum := by
  change (fieldMeasure p).toMeasure.real Set.univ = _
  rw [← source_fst,map_measureReal_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
  exact Detection.total p

theorem Ready.mass (hr : Ready Y k m) (hn : Tendsto N l atTop) (a : Γ) :
    Tendsto (fun z => ((fieldMeasure (H.experiments Y k m z a)).mass : ℝ))
      (atTop.curry l) (𝓝 1) := by
  by_cases ha : a = 0
  · subst a
    simp only [field_mass,(ordinary Y k m _).1,(ordinary Y k m _).2,ContinuousMap.one_apply,
      one_mul,integral_const,probReal_univ,one_smul]
    exact tendsto_const_nhds
  let g : Label Γ := ⟨a,ha⟩
  have h := (Y g).retained.grounded hn (Y g).point
  have ht := (hr g).limit (hr g) hn h h
  rw [sub_self,Real.rpow_zero,one_mul,real_inner_self_eq_norm_sq,P.unit,one_pow] at ht
  exact ht.congr fun _ => (field_mass _).symm

theorem Ready.mixed (hr : Ready Y k m) (hn : Tendsto N l atTop) (a b : Γ) (hab : b ≠ a) :
    Tendsto (fun z => ∫ σ, (H.experiments Y k m z a).X σ * (H.experiments Y k m z b).Y σ ∂vacuum)
      (atTop.curry l) (𝓝 0) := by
  have hm (c : Label Γ) := (hr c).mean hn (H.positive c) ((Y c).point.preparation (H.positive c).le)
    (Y c).adj (H.equal c)
  by_cases ha : a = 0
  · subst a
    simp only [(ordinary Y k m _).1,ContinuousMap.one_apply,one_mul]
    exact (hm ⟨b,hab⟩).2
  by_cases hb : b = 0
  · subst b
    simp only [(ordinary Y k m _).2,ContinuousMap.one_apply,mul_one]
    exact (hm ⟨a,ha⟩).1
  have hg (c : Label Γ) := (Y c).retained.grounded hn (Y c).point
  exact (hr ⟨a,ha⟩).zero (hr ⟨b,hb⟩) hn (hg _) (hg _)
    (fun h => hab (congrArg Subtype.val (H.distinct h)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane
end
