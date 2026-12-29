module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Terminal

/-! Disjointness of the positive fields in successive pressure shells
keeps the pointwise budget independent of the number of shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
    {R n : ℕ} {Ω D H : Finset Site} {a b c w v : Site → ℝ}
    {o : ↥Ω} {F G W A E : Reading ↥Ω}

variable {δ : ℝ} {t : Site → ℝ}

def Load (R n : ℕ) (δ : ℝ) (t : Site → ℝ) : Prop :=
  0 ≤ t ∧ (∀ x, t x ≤ δ) ∧ (∀ x ∈ box R, t x = 0) ∧
    ∀ x ∉ box (1024^n*R), t x = 0

theorem Load.zero (R : ℕ) (hδ : 0 ≤ δ) : Load R 0 δ 0 :=
  ⟨le_rfl,fun _ => hδ,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Dose.small (hw : Dose ν K k R w) {s : ℕ} (hs : s ≤ 2*R)
    (x : Site) (hx : x ∈ box s) : w x = 0 :=
  hw.1.2.1 x (fun h => (Finset.mem_sdiff.mp h).2 (box_subset hs hx))

theorem Dose.large (hw : Dose ν K k R w) {s : ℕ} (hs : 6*R ≤ s)
    (x : Site) (hx : x ∉ box s) : w x = 0 :=
  hw.1.2.1 x (fun h => hx (box_subset hs (Finset.mem_sdiff.mp h).1))

theorem grow (R n : ℕ) : R ≤ 1024^n*R :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem grow_succ (R n : ℕ) : 1024^(n+1)*R = 1024^n*(1024*R) := by
  rw [pow_succ,mul_assoc]

theorem Load.succ (hw : Dose ν K k R w) (hv : Dose ν K k (64*R) v)
    (h₁ : ∀ x, w x ≤ δ) (h₂ : ∀ x, v x ≤ δ) (ht : Load (1024*R) n δ t) :
    Load R (n+1) δ (w+(v+t)) := by
  have hw' : 0 ≤ w := hw.1.1
  have hv' : 0 ≤ v := hv.1.1
  refine ⟨add_nonneg hw' (add_nonneg hv' ht.1),?_,?_,?_⟩
  · intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ box (6*R)
    · rw [hv.small (by omega) x hx,ht.2.2.1 _ (box_subset (by omega) hx),add_zero,add_zero]
      exact h₁ x
    rw [hw.large le_rfl _ hx,zero_add]
    by_cases hy : x ∈ box (1024*R)
    · rw [ht.2.2.1 x hy,add_zero]
      exact h₂ x
    rw [hv.large (by omega) x hy,zero_add]
    exact ht.2.1 x
  · intro x hx
    rw [Pi.add_apply,Pi.add_apply,hw.small (by omega) _ hx,hv.small (by omega) _ hx,
      ht.2.2.1 _ (box_subset (by omega) hx),add_zero,add_zero]
  · intro x hx
    rw [grow_succ] at hx
    have hy : x ∉ box (1024*R) := fun h => hx (box_subset (grow _ _) h)
    rw [Pi.add_apply,Pi.add_apply,hw.large (by omega) _ hy,hv.large (by omega) _ hy,
      ht.2.2.2 _ hx,add_zero,add_zero]

theorem extension (o : ↥Ω) (hD : D ⊆ Ω) (hR : 8 ≤ R)
    (hv : Dose ν K k (64*R) v) (ht : Load (1024*R) n δ t) (a : Site → ℝ) :
    ∃ E : Reading ↥Ω, Ferro E ∧ Supported (beyond Ω R) E ∧
      weight o D (a + (v+t)) = weight o (D ∩ box (8*R)) a * E := by
  obtain ⟨Z,hZ,hz,he⟩ := Cut.outside o hD (show 0 < 8*R by omega)
  have h : ∀ x ∈ box R, (v+t) x = 0 := by
    intro x hx
    rw [Pi.add_apply,hv.small (by omega) _ hx,ht.2.2.1 _ (box_subset (by omega) hx),zero_add]
  refine ⟨Z * field (v+t),hZ.mul (field_ferro (add_nonneg (show 0 ≤ v from hv.1.1) ht.1)),
    Angle.product (hz.mono (beyond_anti (by omega))) (field_beyond Ω h),?_⟩
  rw [weight,he,field_add,weight]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
end
