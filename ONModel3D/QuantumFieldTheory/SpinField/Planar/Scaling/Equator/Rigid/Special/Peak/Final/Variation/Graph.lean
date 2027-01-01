module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Direct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same unit patches pay for the normalization on a physical lattice and
the exponential of the signed observable on a graph with a hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing unit_cost expense)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Direct)
open Source.Strong.Local (cover count price split physical)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C R H r : ℝ}
    {F : Frame} {f g : Point 2 → ℝ} {T : Finset Site} {P : Pricing F.ν B}

structure Graph (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C : ℝ) : Prop where
  cost : 1 ≤ C
  estimate : ∀ {F : Frame}, F.ν = ν → 0 ≤ F.t → F.ρ ∈ Ioc (0:ℝ) 1 →
    ∀ R ≥ (1:ℝ), ∀ f g : Point 2 → ℝ,
    PositiveSource f B → CompactSource g → 0 ≤ g →
    (∀ x, ‖x‖ > R → g x = 0) → (∀ x, 729*R^3*g x ≤ 1) →
    F.mass (affine f g 1) ≤ C * F.mass f ∧
    ∀ D, F.CoversField g D → Price.Exponential D (F.site f) (F.field g) 1 C

theorem graph (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ C, Graph ν B C := by
  obtain ⟨K,hK,hk⟩ := unit_cost hν
  have hb := zero_le_one.trans hB
  obtain ⟨C,hC,hc⟩ := Source.Strong.Local.uniform hν (mul_nonneg hb hK.le)
  refine ⟨C,hC,?_⟩
  intro F hF ht hρ R hR f g hf hg hg' hcut hsmall
  let n := ⌈3*R⌉₊
  let m := ((box n).card : ℝ)
  have hp : 0 < m := (count hR).1
  have hy : PositiveSource (m • g) B := by
    refine ⟨⟨hg.integrable.smul _,hg.compact.smul_left (f := fun _ => m)⟩,fun x => ?_⟩
    exact ⟨mul_nonneg hp.le (hg' x),
      (mul_le_mul_of_nonneg_right (count hR).2 (hg' x)).trans ((hsmall x).trans hB)⟩
  let s := ⌈exp F.t⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (exp_pos _)
  have hd : F.CoversField (m • g) (box (n*s)) :=
    cover hR ht hρ.2 (fun x hx => by simp [hcut x hx])
  have hu := Report.unit_pos hν hs
  have ha : F.cellUnit * Report.unit ν s ≤ K := by
    rw [Frame.cellUnit,hF]
    simpa only [one_mul,expense,one_rpow,mul_one] using
      hk F.t 1 ⟨one_pos,le_rfl⟩ (by rw [one_mul]; exact one_le_exp ht)
  have bound {w : Point 2 → ℝ} (hw : PositiveSource w B) (y : Site) :
      F.site w y ≤ B*K / Report.unit ν s := by
    rw [le_div_iff₀ hu]
    refine (mul_le_mul_of_nonneg_right (hw.site_le hρ.1 y) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha hb
  have hv := price hc hs (Frame.site_nonneg hρ.1 hf.nonneg) (Frame.site_nonneg hρ.1 hy.nonneg)
    (bound hf) (bound hy)
  have hfree : IsFreeBoundaryState betaChi F.ν := by rw [hF]; exact hν
  refine ⟨Source.Strong.Local.physical hfree hρ.1 hf.toCompactSource hg hs hp abs_one.le hd hv,fun D hD => ?_⟩
  have hj : F.CoversField (m • g) D := fun x hx => hD x (fun he => hx (by simp [he]))
  have ho := Frame.covered_field hρ.1 hg
  refine ⟨⟨one_pos,le_rfl⟩,ho,Source.Tail.Band.combine hp one_pos
    (X := fun x => Price.probe D (Source.Strong.Local.patch s (F.site (m • g)) x))
    ?_ (fun _ => Price.probe_bounded ..) ho (hv D)⟩
  intro σ
  rw [split hs (hd.site_support hρ.1),← hj.probe hρ.1 hy.integrable,
    Source.Deformation.field_scale,Pi.smul_apply,smul_eq_mul,div_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
