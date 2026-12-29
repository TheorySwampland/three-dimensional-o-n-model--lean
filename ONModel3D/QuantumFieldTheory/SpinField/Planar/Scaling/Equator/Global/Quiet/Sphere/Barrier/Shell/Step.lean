module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Spin

/-! One transport step on the original induced lattice graph. The
inner deleted set is allowed to come from the previous step, and the
outer graph is cut at the next step before taking the norm. -/

public section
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
    Supported (beyond Ω (8*R)) (weight o H (v+b)) := by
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
    (heq : weight o (Ω \ box (8*R)) c = weight o H (v+b) * E)
    (hF : Continuous F) (hf : Supported (inside Ω R) F)
    {g : ↥Ω → ℝ} (hg : ∀ i : ↥Ω, i.val ∈ box (1024*R) → g i = 0) :
    ∃ L : Reading ↥Ω, Continuous L ∧ Supported (inside Ω (1024*R)) L ∧
      Twist.average (weight o H (v+b)) (L*L) ≤
        (k*k-1) * Twist.average (weight o (D ∩ box (8*R)) (a+w)) (F*F) ∧
      Twist.average (weight o D ((a+w)+c)) (F * Spin.probe g)^2 ≤
        k^2 * Twist.average (weight o (Ω \ box (8*R)) c) (L * Spin.probe g)^2 := by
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
  have hq : weight o D ((a+w)+c) =
      weight o (D ∩ box (8*R)) (a+w) * weight o H (v+b) * M * E := by
    rw [mul_right_comm _ M E,mul_assoc _ (weight o H _) E,← heq]
    simp only [weight,field_add,hM']
    ac_rfl
  have hA := ferro o (D ∩ box (8*R)) (add_nonneg ha (show 0 ≤ w from hw.1.1))
  have hB := ferro o H (add_nonneg (show 0 ≤ v from hv.1.1) hb)
  have ha' : Supported (inside Ω (8*R)) (weight o (D ∩ box (8*R)) (a+w)) := by
    refine weight_supported o (Finset.inter_subset_left.trans hD) Finset.inter_subset_right
      fun x hx => ?_
    rw [Pi.add_apply,hi _ (fun h => hx (box_subset (by omega) h)),hw.1.2.1 _
      (fun h => hx (box_subset (by omega) (Finset.mem_sdiff.mp h).1)),zero_add]
  have hc : Supported (inside Ω (1024*R)) (weight o (left (64*R)) v) :=
    (lift_support hs hv.1 o).mono (region_mono (Finset.sdiff_subset.trans (box_subset (by omega))))
  have hJ : region Ω (inner (64*R)) ⊆ beyond Ω (8*R) := by
    intro i hi
    exact mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property,fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (mem_region.mp hi)).2).2
        (box_subset (by omega) h)⟩)
  have hG : Supported (beyond Ω (512*R-1)) (Spin.probe g) := by
    refine Spin.supported_probe fun i hn => hg _ ?_
    exact box_subset (by omega : 512*R-1 ≤ 1024*R) (by
      by_contra h
      exact hn (mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property,h⟩)))
  rw [heq]
  exact Angle.crossing (separated Ω (8*R)) hA hB hM hE hZ ha' (next_support hv o hH ho)
    (hm.mono (wall Ω (by omega : 0 < R))) (he.mono (beyond_anti (by omega))) hz hc
    (inside_mono (by omega)) (beyond_anti (by omega)) (region_mono Finset.sdiff_subset) hJ
    (inside_mono (by omega)) (region_mono (Finset.inter_subset_left.trans (box_subset (by omega))))
    (disjoint Ω (by omega : 0 < R)) hk h₁ h₂ hq hz' hF hf (Spin.continuous_probe g) hG
    (Spin.zero (hB.mul hE))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
