module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Time

/-! Put a bounded magnetic reading on the near disk. Its reflection
wave is controlled by the same one-point wave at the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Topology InnerProductSpace
open Wall (Observable)
open Mixing (Portion average average_depends average_nonneg spin)
open Wall.Separation.Distance (Ball)

theorem average_bound (p : ℕ) (X : Observable) : ‖wave p (average X)‖ ≤ ‖wave p X‖ := by
  let v := wave p X
  rw [Mixing.wave_average,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  have h₁ := norm_add_le v (spin v)
  have h₂ := norm_add_le (v+spin v) (spin (spin v))
  have h₃ := norm_add_le (v+spin v+spin (spin v)) (spin (spin (spin v)))
  simp only [spin.norm_map,v] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

def slot (F X : Observable) := average (F * average X)

theorem slot_support {p : ℕ} {F X : Observable} (hf : Ball p F)
    (hx : DependsOn X (box p : Set Site)) : DependsOn (slot F X) (box p : Set Site) :=
  average_depends (X := F * average X) fun _ _ he =>
    congrArg₂ (· * ·) (hf.2.1 he) (average_depends hx he)

theorem slot_bound {p : ℕ} {F X : Observable} (hf : Ball p F)
    (hx : DependsOn X (box p : Set Site)) (hn : ∀ σ, 0 ≤ X σ) :
    ‖wave p (slot F X)‖ ≤ ‖wave p X‖ := by
  have hw : Portion (average X) p (F * average X) :=
    ⟨fun _ _ he => congrArg₂ (· * ·) (hf.2.1 he) (average_depends hx he),
     fun σ => mul_nonneg (hf.2.2 σ).1 (average_nonneg hn σ),
     fun σ => mul_le_of_le_one_left (average_nonneg hn σ) (hf.2.2 σ).2⟩
  refine (average_bound p _).trans ((Lp.norm_le_norm_of_ae_le ?_).trans (average_bound p X))
  filter_upwards [hw.plane_nonneg p,hw.plane_le p] with σ ha hb
  exact (Real.norm_of_nonneg ha).trans_le (hb.trans (le_abs_self _))

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {t : ℝ}

def point (d : ℝ) (K : Family N Axial.width) (z : ℕ × ι) : Observable :=
  Axial.width z.1 ^ (-d) • sample K z.1 z.2

def Test (l : Filter ι) (N : ι → ℕ) (t : ℝ) (F : ι → Observable) : Prop :=
  ∀ᶠ i in l, Ball ⌊t * N i⌋₊ (F i)

def vector (K : Family N Axial.width) (d t : ℝ) (F : ι → Observable) (z : ℕ × ι) :=
  wave ⌊t * N z.2⌋₊ (slot (F z.2) (point d K z))

theorem support (d : ℝ) (K : Family N Axial.width) (hn : Tendsto N l atTop) (ht : 0 < t) :
    ∀ᶠ z : ℕ × ι in atTop.curry l, 1 ≤ size (Axial.width z.1) (N z.2) ∧
      DependsOn (point d K z) (box ⌊t * N z.2⌋₊ : Set Site) := by
  obtain ⟨m,hm⟩ := (Axial.far_limit.eventually_gt_atTop (2*t)).exists
  filter_upwards [geometry hn ht hm] with z hz
  exact ⟨hz.1,inside (K := K) (d := d) hz.1 (by have := hz.2.1; omega) (fun _ => rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
