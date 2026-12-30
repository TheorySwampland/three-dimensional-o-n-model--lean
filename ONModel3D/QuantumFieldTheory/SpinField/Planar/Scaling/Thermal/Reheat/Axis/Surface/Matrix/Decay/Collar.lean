module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Island
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Collar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Collar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Surround two remote disks by measured collars. Two small islands
pay for the disk entropies. The remaining term is an unconditioned
thin column at a third scale, also below the inverse mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay

open Filter Set Metric Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Equator.Loop.Time
open Equator.Arm.Opening.Guard (Column)
open Lower.Decay (column_of_norm width_bound ball_position collar_norm)
open scoped Topology Classical

variable {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem collar_info {ω : ℕ → Circle × ℂ} {ε : ℝ}
    (hIsland : Guard.Island) (hThin : Guard.Thin)
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0))
    (ht : Tendsto t U atTop) (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hε : 0 < ε) :
    ∃ L : ℝ, 2 < L ∧ ∀ᶠ i in U, ∀ᶠ n in atTop,
      info (record (b i) n) ∅ (Lower.Contact.test t ω (ball 0 1) i n)
        (Lower.Contact.test t ω (ball (L:ℂ) 1) i n) ≤ ε := by
  let δ := ε/5
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨w,hw,hI⟩ := hIsland 1 δ one_pos hδ
  obtain ⟨v,hv,hT⟩ := hThin 1 δ one_pos hδ
  let K₁ : ℝ := max 1 (1/w)
  let K₃ := max (1+K₁) ((1+K₁)/v)
  let K₂ := max (3*K₃) ((3*K₃)/w)
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  have hK₃ : 1+K₁ ≤ K₃ := le_max_left _ _
  have hK₂ : 3*K₃ ≤ K₂ := le_max_left _ _
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₃' : 0 < K₃ := (by positivity : 0 < 1+K₁).trans_le hK₃
  have hK₂' : 0 < K₂ := (by positivity : 0 < 3*K₃).trans_le hK₂
  let L := 3*K₃+K₂+2
  have hL : 2 < L := by unfold L; linarith only [hK₃',hK₂']
  refine ⟨L,hL,?_⟩
  have hNtop : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  filter_upwards [(hI.scale hK₁').along hNtop hz,(hI.scale hK₂').along hNtop hz,
    (hT.scale hK₃').along hNtop hz] with i hi₁ hi₂ hi₃
  let N := exp (t i)
  let r₁ := K₁*N
  let r₂ := K₂*N
  let r₃ := K₃*N
  have hN : 0 < N := exp_pos _
  have hr₃ : 0 < r₃ := mul_pos hK₃' hN
  let P := Lower.Contact.test t ω (ball 0 1) i 0
  let Q := Lower.Contact.test t ω (ball (L:ℂ) 1) i 0
  have hp (x) (hx : x ∈ P) : ‖position (ω i) x‖ ≤ N := by
    simpa only [smul_zero,sub_zero] using (ball_position hN hx).le
  have hq (x) (hx : x ∈ Q) : 3*r₃+r₂ < ‖position (ω i) x‖ := by
    have hx' := ball_position hN hx
    have ht := dist_triangle (N • (L:ℂ)) (position (ω i) x) 0
    simp only [dist_eq_norm,sub_zero,norm_smul,Real.norm_eq_abs,Complex.norm_real,
      abs_of_pos hN,abs_of_pos (zero_lt_two.trans hL)] at ht
    rw [norm_sub_rev] at hx'
    have hL' : N*L = 3*r₃+r₂+2*N := by unfold L r₃ r₂; ring
    linarith only [ht,hx',hL',hN]
  obtain ⟨M,hM⟩ := exists_nat_gt (3*r₃+r₂+2)
  filter_upwards [Equator.Plane.Limit.eventually_layer P,Equator.Plane.Limit.eventually_layer Q,
    hi₁ (ω i) (hω i),hi₂ (ω i) (hω i),Guard.window_bound (b i) (box M) hδ]
    with n hP hQ hn₁ hn₂ hn₃
  let C := Lower.Contact.collar n (ω i) r₁ P
  let W := (Equator.Plane.layer n).filter fun x => ‖position (ω i) x‖ < 3*r₃
  let D := Lower.Contact.collar n (ω i) r₂ W
  have hW : W ⊆ Equator.Plane.layer n := Finset.filter_subset _ _
  have hWP (x) (hx : x ∈ W) : ‖position (ω i) x‖ ≤ 3*r₃ := (Finset.mem_filter.mp hx).2.le
  have hr₁ : N ≤ r₁ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁ hN.le
  have hr₁₃ : N+r₁ ≤ r₃ := by
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hK₃ hN.le
  have hr₃₂ : 3*r₃ ≤ r₂ := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK₂ hN.le
  have hpW : P ⊆ W := fun x hx => Finset.mem_filter.mpr ⟨hP hx,by
    linarith only [hp x hx,hr₁₃,hr₁,hN,hr₃]⟩
  have hCp (x) (hx : x ∈ C) : ‖position (ω i) x‖ ≤ N+r₁ := collar_norm hp hx
  have hcW : C ⊆ W := fun x hx => Finset.mem_filter.mpr ⟨Lower.Contact.collar_subset _ _ _ _ hx,by
    linarith only [hCp x hx,hr₁₃,hr₃]⟩
  have hDp (x) (hx : x ∈ D) : ‖position (ω i) x‖ ≤ 3*r₃+r₂ := collar_norm hWP hx
  have hPC : Disjoint P C := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2.1 hx
  have hWD : Disjoint W D := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2.1 hx
  have hWQ : Disjoint W Q := Finset.disjoint_left.mpr fun x hx hy => by
    linarith only [hWP x hx,hq x hy,(show 0 ≤ r₂ from mul_nonneg hK₂'.le hN.le)]
  have hDQ : Disjoint D Q := Finset.disjoint_left.mpr fun x hx hy => (hq x hy).not_ge (hDp x hx)
  have h₂ : record (b i) n C P ≤ δ := by
    apply hn₁ C P (Lower.Contact.collar_subset _ _ _ _) (Lower.Contact.target_subset_sdiff hP)
    · intro x hx
      apply column_of_norm (hp x hx)
      · change N ≤ w*r₁
        simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (width_bound (b := 1) hw) hN.le
      · change N ≤ 2*r₁
        linarith only [hr₁,hN]
    intro x hx y hy hxy
    change ‖position (ω i) x - position (ω i) y‖ ≤ 1*r₁ at hxy
    exact Lower.Contact.near_target hx hy (by simpa only [one_mul] using hxy)
  have h₄ : record (b i) n D W ≤ δ := by
    apply hn₂ D W (Lower.Contact.collar_subset _ _ _ _) (Lower.Contact.target_subset_sdiff hW)
    · intro x hx
      apply column_of_norm (hWP x hx)
      · change 3*r₃ ≤ w*r₂
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (width_bound (b := 3*K₃) hw) hN.le
      · change 3*r₃ ≤ 2*r₂
        linarith only [hr₃₂,hr₃]
    intro x hx y hy hxy
    change ‖position (ω i) x - position (ω i) y‖ ≤ 1*r₂ at hxy
    exact Lower.Contact.near_target hx hy (by simpa only [one_mul] using hxy)
  have hCD : ∀ x ∈ Equator.Prior.flat C, ∀ y ∈ Equator.Prior.flat D, 1*r₃ ≤ ‖x-y‖ := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Equator.Arm.Opening.Guard.flat_mem.mp hx
    obtain ⟨b,hb,rfl⟩ := Equator.Arm.Opening.Guard.flat_mem.mp hy
    have hb' : 3*r₃ ≤ ‖position (ω i) b‖ := by
      by_contra! h
      exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mpr
        ⟨Lower.Contact.collar_subset _ _ _ _ hb,h⟩)
    have ht := dist_triangle (position (ω i) b) (position (ω i) a) 0
    simp only [dist_eq_norm,sub_zero] at ht
    rw [norm_sub_rev] at ht
    have hg := Equator.Arm.Opening.Guard.spot_le (ω i) (Equator.Plane.place a) (Equator.Plane.place b)
    rw [Equator.Arm.Opening.Guard.spot_place,Equator.Arm.Opening.Guard.spot_place] at hg
    linarith only [ht,hg,hb',hCp a ha,hr₁₃]
  have hthin := hi₃ (ω i) (hω i) (Equator.Prior.flat C) (Equator.Prior.flat D) (Equator.Arm.Opening.Guard.flat_flat C)
    (fun x hx => by
      obtain ⟨a,ha,rfl⟩ := Equator.Arm.Opening.Guard.flat_mem.mp hx
      rw [Equator.Arm.Opening.Guard.spot_place]
      apply column_of_norm (hCp a ha)
      · change N+r₁ ≤ v*r₃
        simpa only [mul_assoc,add_mul,one_mul] using
          mul_le_mul_of_nonneg_right (width_bound (b := 1+K₁) hv) hN.le
      · change N+r₁ ≤ 2*r₃
        linarith only [hr₁₃,hr₃]) hCD
  have hbox {A : Finset Sweep.Site}
      (hA : ∀ x ∈ A, ‖position (ω i) x‖ ≤ 3*r₃+r₂) : Equator.Prior.flat A ⊆ box M := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Equator.Arm.Opening.Guard.flat_mem.mp hx
    apply Equator.Arm.Opening.Guard.mem_box.mpr
    apply le_trans (Equator.Arm.Opening.Guard.bounded (hω i) (by rfl) ?_) hM.le
    rw [Equator.Arm.Opening.Guard.spot_place]
    exact hA a ha
  have hclass := hn₃ ∅ (Finset.empty_subset _) (Equator.Prior.flat C)
    (hbox fun x hx => by linarith only [hCp x hx,hr₁₃,hr₃,hr₃₂]) (Equator.Prior.flat D) (hbox hDp)
  have hread := Square.two_readings (b i) (Z := ∅) (Finset.empty_subset _)
    (by simpa using hW) (by simpa using Lower.Contact.collar_subset n (ω i) r₂ W)
    (by simpa using hQ) hpW hcW hPC hWD hWQ hDQ
  have hempty : Equator.Prior.flat ∅ = ∅ := Finset.image_empty _
  simp only [Finset.empty_union,hempty] at hread
  have hclass' : Equator.Prior.cmi (sample (b i) n) ∅ (Equator.Prior.flat C) (Equator.Prior.flat D) ≤ δ+δ :=
    hclass.trans (add_le_add hthin le_rfl)
  have hsum : 5*δ = ε := by unfold δ; ring
  exact hread.trans (by linarith only [hclass',h₂,h₄,hsum])

theorem distant (hIsland : Guard.Island) (hThin : Guard.Thin)
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0))
    (ht : Tendsto t U atTop) : Distant b t U :=
  fun _ hε => collar_info hIsland hThin hz ht (fun _ => by simp [mem_cell]) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay
end
