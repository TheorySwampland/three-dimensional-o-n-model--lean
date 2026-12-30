module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Iteration

/-! Attenuation through a stack of shells for an arbitrary bounded odd
reading outside. The bound contains the supremum of the outer reading,
so a prediction from a wall may be used in place of a single spin. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)
open Sphere.Barrier
open Sphere.Barrier.Shell hiding step iterate

local notation "wt" => Sphere.Barrier.Shell.weight

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
    {R n : ℕ} {Ω D H : Finset Site} {a b c w v : Site → ℝ}
    {o : ↥Ω} {F G W E : Reading ↥Ω} {δ C : ℝ}

theorem odd_zero (h : Ferro W) (hG : ∀ z, G z⁻¹ = -G z) : Twist.average W G = 0 := by
  have hi := integral_inv_eq_self (fun z => G z * W z) (XY.product ↥Ω)
  simp only [h.even _, hG, neg_mul, integral_neg] at hi
  rw [Twist.average, neg_eq_self.mp hi, zero_div]

theorem square_le (hW : Ferro W) (hF : Continuous F) (h : ∀ z, |F z| ≤ C) :
    Twist.average W (F*F) ≤ C^2 := by
  have hm := Twist.total_pos hW.continuous hW.pos
  rw [Twist.average,div_le_iff₀ hm,← integral_const_mul]
  refine integral_mono
    (((hF.mul hF).mul hW.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul hW.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun z => mul_le_mul_of_nonneg_right ?_ (hW.pos z).le
  change F z * F z ≤ C^2
  rw [← sq]
  exact sq_le_sq' (abs_le.mp (h z)).1 (abs_le.mp (h z)).2

private theorem next_left (hΩ : Pressure.volume (64*R) ⊆ Ω) (hH : H ⊆ Ω \ box (8*R))
    (hh : (Ω \ box (8*R)) ∩ box (1024*R) ⊆ H) :
    H ∩ box (8*(64*R)) = left (64*R) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hm,hn⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hn,fun he => (Finset.mem_sdiff.mp (hH hm)).2
      (box_subset (by omega) he)⟩
  · intro hx
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨hh (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨hΩ (left_subset _ hx),fun he => hn (box_subset (by omega) he)⟩,box_subset (by omega) hm⟩),hm⟩

private theorem next_support (hv : Dose ν K k (64*R) v)
    (o : ↥Ω) (hH : H ⊆ Ω \ box (8*R)) (hb : ∀ x ∈ box (1024*R), b x = 0) :
    Supported (beyond Ω (8*R)) (wt o H (v+b)) := by
  have hx : Supported (region Ω H) (induced betaChi o H) :=
    induced_depends betaChi o (hH.trans Finset.sdiff_subset)
  refine Angle.product (hx.mono (region_mono hH)) (field_beyond Ω fun x hx => ?_)
  have hn : x ∉ middle (64*R) :=
    fun h => (Finset.mem_sdiff.mp h).2 (box_subset (by omega) hx)
  rw [Pi.add_apply,hv.1.2.1 _ hn,hb _ (box_subset (by omega) hx),zero_add]

theorem step (hR : 8 ≤ R) (hk : 1 < k)
    (hw : Dose ν K k R w) (hv : Dose ν K k (64*R) v)
    (hr : Pressure.volume R ⊆ Ω) (hs : Pressure.volume (64*R) ⊆ Ω)
    (hD : D ⊆ Ω) (hu : Ω \ box (R/8) ⊆ D)
    (hH : H ⊆ Ω \ box (8*R)) (hh : (Ω \ box (8*R)) ∩ box (1024*R) ⊆ H)
    (ha : 0 ≤ a) (hi : ∀ x ∉ box R, a x = 0)
    (hb : 0 ≤ b) (ho : ∀ x ∈ box (1024*R), b x = 0)
    (hE : Ferro E) (he : Supported (beyond Ω (1024*R)) E)
    (heq : wt o (Ω \ box (8*R)) c = wt o H (v+b) * E)
    (hF : Continuous F) (hf : Supported (inside Ω R) F)
    (hG : Continuous G) (hGo : ∀ z, G z⁻¹ = -G z)
    (hg : Supported (beyond Ω (1024*R)) G) :
    ∃ L : Reading ↥Ω, Continuous L ∧ Supported (inside Ω (1024*R)) L ∧
      Twist.average (wt o H (v+b)) (L*L) ≤
        (k*k-1) * Twist.average (wt o (D ∩ box (8*R)) (a+w)) (F*F) ∧
      Twist.average (wt o D ((a+w)+c)) (F * G)^2 ≤
        k^2 * Twist.average (wt o (Ω \ box (8*R)) c) (L * G)^2 := by
  have hl : left R ⊆ D := fun _ h => hu (Finset.mem_sdiff.mpr
    ⟨hr (left_subset R h),(Finset.mem_sdiff.mp h).2⟩)
  have hj : D \ box (8*R) = Ω \ box (8*R) := by
    refine Finset.Subset.antisymm (Finset.sdiff_subset_sdiff hD (Finset.Subset.refl _)) ?_
    intro x hx
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mpr
      ⟨hm,fun h => hn (box_subset (by omega) h)⟩),hn⟩
  have h₁ := hw.inside hR (zero_le_one.trans hk.le) hr o hD hl ha hi
  obtain ⟨h₂,Z,hZ,hz,hz'⟩ := hv.outside (by omega) (zero_le_one.trans hk.le) hs o
    (hH.trans Finset.sdiff_subset) (next_left hs hH hh) hb
    (fun _ h => ho _ (box_subset (by omega) h))
  rw [show 8*(64*R) = 512*R by omega] at h₂ hz
  obtain ⟨M,hM,hm,hM'⟩ := Cut.split o hD (by omega : 0 < 8*R)
  rw [hj] at hM'
  have hq : wt o D ((a+w)+c) =
      wt o (D ∩ box (8*R)) (a+w) * wt o H (v+b) * M * E := by
    rw [mul_right_comm _ M E,mul_assoc _ (wt o H _) E,← heq]
    simp only [Sphere.Barrier.Shell.weight,field_add,hM']
    ac_rfl
  have hA := ferro o (D ∩ box (8*R)) (add_nonneg ha (show 0 ≤ w from hw.1.1))
  have hB := ferro o H (add_nonneg (show 0 ≤ v from hv.1.1) hb)
  have ha' : Supported (inside Ω (8*R)) (wt o (D ∩ box (8*R)) (a+w)) := by
    refine weight_supported o (Finset.inter_subset_left.trans hD) Finset.inter_subset_right
      fun x hx => ?_
    rw [Pi.add_apply,hi _ (fun h => hx (box_subset (by omega) h)),hw.1.2.1 _
      (fun h => hx (box_subset (by omega) (Finset.mem_sdiff.mp h).1)),zero_add]
  have hc : Supported (inside Ω (1024*R)) (wt o (left (64*R)) v) :=
    (lift_support hs hv.1 o).mono (region_mono (Finset.sdiff_subset.trans (box_subset (by omega))))
  have hJ : region Ω (inner (64*R)) ⊆ beyond Ω (8*R) := by
    intro i hi
    exact mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property,fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (mem_region.mp hi)).2).2
        (box_subset (by omega) h)⟩)
  have hG' : Supported (beyond Ω (512*R-1)) G := hg.mono (beyond_anti (by omega))
  rw [heq]
  exact Angle.crossing (separated Ω (8*R)) hA hB hM hE hZ ha' (next_support hv o hH ho)
    (hm.mono (wall Ω (by omega : 0 < R))) (he.mono (beyond_anti (by omega))) hz hc
    (inside_mono (by omega)) (beyond_anti (by omega)) (region_mono Finset.sdiff_subset) hJ
    (inside_mono (by omega)) (region_mono (Finset.inter_subset_left.trans (box_subset (by omega))))
    (disjoint Ω (by omega : 0 < R)) hk h₁ h₂ hq hz' hF hf hG hG'
    (odd_zero (hB.mul hE) hGo)

private theorem combine {a b c d e : ℝ} (hk : 1 < k) (he : 0 ≤ e)
    (hx : a ≤ k^2*b) (hy : b ≤ loss k ^ n * c * e) (hz : c ≤ (k*k-1)*d) :
    a ≤ loss k ^ (n+1) * d * e := by
  refine hx.trans ((mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (pow_nonneg (loss_nonneg hk) _)) he)) (sq_nonneg _)).trans_eq ?_)
  rw [pow_succ]
  unfold loss
  ring

/-- The outer reading is bounded and odd, but otherwise arbitrary. -/
theorem iterate (o : ↥Ω) (hR : 8 ≤ R) (hk : 1 < k) (hδ : 0 ≤ δ)
    (hs : Stock ν K k δ Ω R n) (hD : D ⊆ Ω) (hu : Ω \ box (R/8) ⊆ D)
    (ha : 0 ≤ a) (hi : ∀ x ∉ box R, a x = 0) (hG : Continuous G)
    (hGo : ∀ z, G z⁻¹ = -G z) (hc : ∀ z, |G z| ≤ C)
    (ho : Supported (beyond Ω (1024^n*R)) G) :
    ∃ (t : Site → ℝ) (H : Finset Site) (b : Site → ℝ) (E : Reading ↥Ω),
      Load R n δ t ∧ H ⊆ D ∧ D ∩ box R ⊆ H ∧ 0 ≤ b ∧ (∀ x ∈ box R, b x = 0) ∧
      Ferro E ∧ Supported (beyond Ω R) E ∧ wt o D (a+t) = wt o H (a+b) * E ∧
      ∀ F : Reading ↥Ω, Continuous F → Supported (inside Ω R) F →
        Twist.average (wt o D (a+t)) (F * G)^2 ≤
          loss k ^ n * Twist.average (wt o H (a+b)) (F*F) * C^2 := by
  induction n generalizing R D a with
  | zero =>
    refine ⟨0,D,0,1,Load.zero R hδ,Finset.Subset.refl _,Finset.inter_subset_left,le_rfl,
      fun _ _ => rfl,ferro_one Ω,fun _ _ _ => rfl,(mul_one _).symm,?_⟩
    intro F hF _
    rw [add_zero,pow_zero,one_mul]
    exact (cauchy (ferro o D ha) hF hG).trans (mul_le_mul_of_nonneg_left
      (square_le (ferro o D ha) hG hc) (Angle.square_nonneg (ferro o D ha) _))
  | succ n ih =>
    rw [Stock] at hs
    obtain ⟨⟨hr,w,hw,hw'⟩,⟨hs,v,hv,hv'⟩,ht⟩ := hs
    rw [grow_succ] at ho
    have hf : Ω \ box (1024*R/8) ⊆ Ω \ box (8*R) :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (box_subset (by omega))
    obtain ⟨t,H,b,E,hl,hH,hh,hb,hb',hE,he,heq,h⟩ := ih
      (by omega : 8 ≤ 1024*R) ht Finset.sdiff_subset hf (show 0 ≤ v from hv.1.1)
      (hv.large (by omega)) ho
    obtain ⟨Z,hZ,hz,hz'⟩ := extension o hD hR hv hl (a+w)
    refine ⟨w+(v+t),D ∩ box (8*R),w,Z,Load.succ hw hv hw' hv' hl,Finset.inter_subset_left,
      Finset.inter_subset_inter (Finset.Subset.refl _) (box_subset (by omega)),hw.1.1,
      hw.small (by omega),hZ,hz,by rw [← add_assoc,hz'],?_⟩
    intro F hF h₁
    obtain ⟨L,hL,h₂,h₃,h₄⟩ := step hR hk hw hv hr hs hD hu hH hh ha hi hb hb' hE he heq
      hF h₁ hG hGo (ho.mono (beyond_anti (grow _ _)))
    rw [← add_assoc]
    exact combine hk (sq_nonneg C) h₄ (h L hL h₂) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
