module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact perturbation of height O(r/R³) in a ball of radius 8R changes the weight by at most a fixed multiple of r on any finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open scoped Topology
open StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap
open Strong.Local (index center count near inside)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}


namespace Band
open Equator.Quiet.Profile.Insertion (unit_cost expense)

def Allow (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C : ℝ) :=
  ∀ {F : Frame}, F.ν = ν → 0 ≤ F.t → F.ρ ∈ Ioc (0:ℝ) 1 →
    ∀ {f g : Point 2 → ℝ}, PositiveSource f B → CompactSource g → 0 ≤ g →
    ∀ R ≥ (1:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, (∀ x, R^3*g x ≤ B*r) →
    ∀ z : Site, (∀ x, g x ≠ 0 → dist x (F.position z) ≤ 8*R) →
    ∀ D, F.CoversField g D → Price.mean D (F.site f) (fun σ => |F.weight g σ-1|) ≤ C*r

theorem allow (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ C ≥ (1:ℝ), Allow ν B C := by
  obtain ⟨K,hK,hk⟩ := unit_cost hν
  let B' := 729*4^3*B
  have hb : B ≤ B' := by unfold B'; linarith only [hB]
  have hp := zero_le_one.trans (hB.trans hb)
  obtain ⟨C,hC,hc⟩ := Strong.Local.uniform hν (mul_nonneg hp hK.le)
  refine ⟨C,hC,?_⟩
  intro F hF ht hρ f g hf hg hg' R hR r hr he z hz D hd
  let n := ⌈3*(4*R)⌉₊
  let s := ⌈exp F.t⌉₊
  let m := ((box n).card:ℝ)
  let w := (m/r) • g
  have hs : 0 < s := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨hm,hm'⟩ := count (by linarith only [hR] : 1 ≤ 4*R)
  have hm₀ : 0 < m := hm
  have hr₀ := hr.1
  have hw : PositiveSource w B' := by
    refine ⟨⟨hg.integrable.smul _,hg.compact.smul_left (f := fun _ => m/r)⟩,fun x => ?_⟩
    change m/r * g x ∈ Icc 0 B'
    refine ⟨mul_nonneg (by positivity) (hg' _),?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hr₀]
    unfold B'
    refine (mul_le_mul_of_nonneg_right hm' (hg' x)).trans ?_
    linarith only [he x]
  have hu := Report.unit_pos hν hs
  have ha : F.cellUnit * Report.unit ν s ≤ K := by
    rw [Frame.cellUnit,hF]
    simpa only [one_mul,expense,one_rpow,mul_one] using
      hk F.t 1 ⟨one_pos,le_rfl⟩ (by rw [one_mul]; exact one_le_exp ht)
  have bound {v : Point 2 → ℝ} (hv : PositiveSource v B') (y : Site) :
      F.site v y ≤ B'*K / Report.unit ν s := by
    rw [le_div_iff₀ hu]
    refine (mul_le_mul_of_nonneg_right (hv.site_le hρ.1 y) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha hp
  have hf' : PositiveSource f B' := ⟨hf.toCompactSource,
    fun x => ⟨(hf.range x).1,(hf.range x).2.trans hb⟩⟩
  have ha' : F.CoversField w (move z (box (n*s))) :=
    cover hR ht hρ.2 (fun x hx => hz x (fun he => hx (by simp [w,he])))
  have hd' : F.CoversField w D := fun x hx => hd x (fun he => hx (by simp [w,he]))
  have hi : Price.Exponential D (F.site f) (F.field g) r C := by
    refine ⟨hr,Frame.covered_field hρ.1 hg,combine hm₀ hr.1
      (X := fun x => Price.probe D (piece z s (F.site w) x)) ?_
      (fun _ => Price.probe_bounded ..) (Frame.covered_field hρ.1 hg)
      (price hc hs (Frame.site_nonneg hρ.1 hf.nonneg) (Frame.site_nonneg hρ.1 hw.nonneg)
        (bound hf') (bound hw) D z)⟩
    intro σ
    rw [split hs (ha'.site_support hρ.1),← hd'.probe hρ.1 hw.integrable]
    exact congrFun (Deformation.field_scale F g (m/r)) σ
  rw [mul_comm C]
  exact hi.increment

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
