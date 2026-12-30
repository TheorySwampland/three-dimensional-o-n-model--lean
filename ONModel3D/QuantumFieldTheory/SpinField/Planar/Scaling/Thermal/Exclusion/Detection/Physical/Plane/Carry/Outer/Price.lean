module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Cluster

/-! Take the two actual sources at the same small physical
radius, then translate them into the common box. The construction
also applies to the zero label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg prediction_smul)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Infinity (product_price)
open Density (vertical Paid)
open Delete.Exterior (radius_limit)
open Boundary (centered)
open scoped Classical Topology

namespace Outer

variable {ι : Type*} {l : Filter ι} {N c : ι → ℕ} {X Z : ι → Reading}
    {b δ : ℝ} {n q r : ℕ}

private theorem fit (hn : Tendsto N l atTop) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (k : ℕ) (hxy : k*x < y) :
    ∀ᶠ i in l, k*⌊x*N i⌋₊ < ⌊y*N i⌋₊ := by
  have ht := ((radius_limit hn hx).const_mul (k:ℝ)).eventually_lt (radius_limit hn hy) hxy
  filter_upwards [ht,hn.eventually_gt_atTop 0] with i hi hp
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hi
  exact_mod_cast hi

theorem pair_paid (hn : Tendsto N l atTop) (hδ : 0 < δ) (hb : 2*δ < b)
    (hX : Heat.Source l N X) (hY : Heat.Source l N Z) (A : ℝ) :
    Paid l (fun i => ⌊b*N i⌋₊) (fun i => A • pairAt ⌊δ*N i⌋₊ (X i) (Z i)) := by
  let q := min 1 (δ/32)
  have hq : 0 < q := by unfold q; positivity
  have hg : (16:ℕ)*q < (δ:ℝ) := by
    norm_num
    linarith only [show q ≤ δ/32 from min_le_right _ _,hδ]
  obtain ⟨B,hB,hx⟩ := hX.price q hq (min_le_left _ _)
  obtain ⟨E,hE,hy⟩ := hY.price q hq (min_le_left _ _)
  obtain ⟨D,hD,hd⟩ := product_bound
  refine ⟨|A| * (D * (B*E)) + 1,by positivity,?_⟩
  filter_upwards [((tendsto_nat_floor_mul_atTop _ hq).comp hn).eventually_ge_atTop 2,
    fit hn hq hδ 16 hg,fit hn hδ (show 0 < b by linarith) 2 (by simpa using hb),hx,hy]
    with i hi hu hv hiX hiY
  have hp := hd hi hu hv hiX.1 hiX.2.1 hiY.1 hiY.2.1
  refine ⟨((hiX.1.translate (Pi.single 2 (⌊δ*N i⌋₊:ℤ))).mul
    (hiY.1.translate (Pi.single 2 (-(⌊δ*N i⌋₊:ℤ))))).smul _,
    fun _ _ he => congrArg (A * ·) (hp.1 he),?_⟩
  rw [prediction_smul]
  exact (mul_le_mul_of_nonneg_left (hp.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hiX.2.2 hiY.2.2 (prediction_nonneg ..) hB.le) hD.le)) (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)

variable {Γ : Type*} [AddCommGroup Γ] {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {L : Filter (ℕ × ι)}

theorem transported_paid (hr : Ready Y k m) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hm : 2*δ < Axial.far m) (hl : L ≤ atTop.curry l) (hb : 2*δ < b) (t : ℝ) (a : Γ) :
    Paid L (fun z => ⌊b*N z.2⌋₊)
      (fun z => centered (height t (N z.2)) (transported Y k m t δ z a).source) := by
  have hh : Tendsto (N ∘ Prod.snd) L atTop :=
    hn.comp (tendsto_snd.mono_left (hl.trans curry_le_prod))
  by_cases ha : a = 0
  · subst a
    have he (z : ℕ × ι) :
        centered (height t (N z.2)) (transported Y k m t δ z 0).source = fun _ => 1 := by
      funext σ
      simp [centered,Pair.source,(transported_zero Y k m t δ z).1,
        (transported_zero Y k m t δ z).2]
    simp only [he]
    refine ⟨1,one_pos,?_⟩
    filter_upwards [((tendsto_nat_floor_mul_atTop _ (show 0 < b by linarith)).comp hh).eventually_gt_atTop 0]
      with z hz
    have h1 : IsBoundedObservable (fun _ => 1) := .of_continuous continuous_const
    refine ⟨h1,fun _ _ _ => rfl,(Stress.Fixed.Construction.prediction_le_integral hz h1.1
      (h1.integrable _)).trans_eq ?_⟩
    simp
  let e : Label Γ := ⟨a,ha⟩
  let d := P.bottom (H.charge e)
  have h₁ := (price_of_preparation hn hl (H.positive e).le (Y e).bound.le
    ((Y e).point.preparation (H.positive e).le)).1
  have h₂ := (price_of_preparation (χ := H.adjoint e) hn hl (by rw [H.equal]; exact (H.positive e).le)
    (Y e).bound.le (Y e).adj).1
  rw [H.equal] at h₂
  obtain ⟨D,hD,hd⟩ := pair_paid hh hδ hb h₂ h₁ (Axial.far m ^ (2*d))
  refine ⟨D,hD,?_⟩
  filter_upwards [translated hr hn hδ hm hl t e,hd] with z hz hu
  have he : centered (height t (N z.2)) (transported Y k m t δ z e.val).source =
      Axial.far m ^ (2*d) • pairAt ⌊δ*N z.2⌋₊
        (Primary.point d (Axial.conjugate (Y e).K) z.1 z.2)
        (Primary.point d (Y e).K z.1 z.2) := by
    funext σ
    dsimp only [centered,Function.comp_apply,Pair.source]
    rw [hz.1,hz.2,stack,stack,neg_add_cancel_left,sub_eq_add_neg,neg_add_cancel_left]
    rw [mul_assoc]
    rfl
  rw [show a = e.val from rfl,he]
  exact hu

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
