module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The window cost is uniform over all finite volumes containing
the reading. The applied background may extend past that volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian Filter Real MeasureTheory StatisticalMechanics Set
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open QFTInfra.Foundation (Point)

structure PositiveSource (f : Point 2 → ℝ) (B : ℝ) : Prop extends CompactSource f where
  range : ∀ x, f x ∈ Icc 0 B

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C v : ℝ} {N : ℕ}
    {F : Frame} {f g : Point 2 → ℝ} {D : Finset Site}

theorem PositiveSource.nonneg (h : PositiveSource f B) : 0 ≤ f := fun x => (h.range x).1

theorem PositiveSource.site_le (h : PositiveSource f B) (hρ : 0 < F.ρ) (z : Site) :
    F.site f z ≤ B * F.cellUnit := Frame.site_le hρ h.integrable fun x _ => (h.range x).2

theorem Frame.CoversField.probe (h : F.CoversField f D) (hρ : 0 < F.ρ) (hf : Integrable f) :
    F.field f = Price.probe D (F.site f) :=
  funext (h.field_eq hρ hf)

structure LocalCost (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C : ℝ) (N : ℕ) : Prop where
  positive : 0 < C
  window : ∀ {F : Frame}, F.ν = ν → 0 < F.ρ →
    ∀ {v : ℝ}, v ∈ Ioc (0:ℝ) 1 → 1 ≤ v*exp F.t → N ≤ ⌈v*exp F.t⌉₊ →
    ∀ {g f : Point 2 → ℝ}, PositiveSource g B → PositiveSource f B →
    ∀ {z : Site}, F.CoversField f (move z (box ⌈v*exp F.t⌉₊)) →
    ∀ {D : Finset Site}, F.CoversField f D →
      Price.Exponential D (F.site g) (F.field f) (expense v) C

theorem local_cost (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ N : ℕ, LocalCost ν B C N := by
  obtain ⟨K,hK,hk⟩ := unit_cost hν
  obtain ⟨C,hC,hc⟩ := Price.local_bound hν (show 0 ≤ 3*B*K by positivity)
  obtain ⟨N,hn⟩ := eventually_atTop.mp hc
  refine ⟨2*C,N,by positivity,?_⟩
  intro F hF hρ v hv hl hN g f hg hf z hz D hd
  let s := ⌈v*exp F.t⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)
  have hu := Report.unit_pos hν hs
  have ht : F.cellUnit * Report.unit ν s ≤ K * expense v := by
    rw [Frame.cellUnit,hF]
    exact hk _ _ hv hl
  have hr := expense_mem hv
  have hp := hr.1
  have bound (w : Point 2 → ℝ) (hw : PositiveSource w B) (y : Site) :
      F.site w y * Report.unit ν s ≤ B*K*expense v := by
    refine (mul_le_mul_of_nonneg_right (hw.site_le hρ y) hu.le).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hB
  have h₁ (y : Site) : F.site g y * Report.unit ν s ≤ B*K :=
    (bound g hg y).trans (mul_le_of_le_one_right (mul_nonneg hB hK.le) hr.2)
  rw [hd.probe hρ hf.integrable]
  refine (hn s hN).exponential z D hr (Frame.site_nonneg hρ hg.nonneg)
    (Frame.site_nonneg hρ hf.nonneg) (fun y _ => ?_) (hz.site_support hρ) (fun y _ => ?_)
  · rw [le_div_iff₀ hu]
    linarith only [h₁ y,mul_nonneg hB hK.le]
  have h₂ : 2 / expense v * (F.site f y * Report.unit ν s) ≤ 2*B*K := by
    refine (mul_le_mul_of_nonneg_left (bound f hf y) (div_pos two_pos hp).le).trans_eq ?_
    field_simp
  rw [le_div_iff₀ hu,add_mul,mul_assoc (2 / expense v)]
  linarith only [h₁ y,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
