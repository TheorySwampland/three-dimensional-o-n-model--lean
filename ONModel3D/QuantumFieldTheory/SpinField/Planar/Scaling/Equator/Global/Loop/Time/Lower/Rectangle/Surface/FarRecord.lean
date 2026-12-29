module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Collar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Collar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Join
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two sampled collars control information with the full exterior of a
disk. The near patch has a physical diameter bound and the far patch
can extend to the edge of the finite layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter Set Metric Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open NonGaussian (betaChi)
open Arm.Opening.Guard (Column)
open Decay (column_of_norm width_bound collar_norm)
open scoped Topology Classical

theorem far_record {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Filter ℕ} {ω : ℕ → Circle × ℂ} {L ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hL : 0 < L) (hε : 0 < ε)
    (A : ℕ → Finset Sweep.Site) (hA : ∀ i, ∀ x ∈ A i, ‖position (ω i) x‖ ≤ exp (t i)*L) :
    ∃ R : ℝ, L < R ∧ ∀ᶠ i in U, ∀ᶠ n in atTop,
      A i ⊆ Plane.layer n ∧ ∀ Q : Finset Sweep.Site, Q ⊆ Plane.layer n →
        (∀ x ∈ Q, exp (t i)*R ≤ ‖position (ω i) x‖) →
        Disjoint (A i) Q ∧ info (Plane.record n) ∅ (A i) Q ≤ ε := by
  let δ := ε/5
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hsl := Arm.Opening.Guard.slit hν (Arm.Opening.Guard.dense hν)
  obtain ⟨w,hw,hI⟩ := Arm.Opening.Guard.island hν hsl Prior.Sheet.moment Prior.small_bound 1 δ one_pos hδ
  obtain ⟨v,hv,hT⟩ := Arm.Opening.Guard.thin_of_germ hν (Arm.Opening.Guard.germ hν) 1 δ one_pos hδ
  let K₁ : ℝ := max 1 (1/w)
  let K₃ := max (1+K₁) ((1+K₁)/v)
  let K₂ := max (3*K₃) ((3*K₃)/w)
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  have hK₃ : 1+K₁ ≤ K₃ := le_max_left _ _
  have hK₂ : 3*K₃ ≤ K₂ := le_max_left _ _
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₃' : 0 < K₃ := (by positivity : 0 < 1+K₁).trans_le hK₃
  have hK₂' : 0 < K₂ := (by positivity : 0 < 3*K₃).trans_le hK₂
  let R := (3*K₃+K₂+2)*L
  have hR : L < R := by
    have hb : 1 < 3*K₃+K₂+2 := by linarith only [hK₃',hK₂']
    simpa only [R,one_mul] using mul_lt_mul_of_pos_right hb hL
  refine ⟨R,hR,?_⟩
  have hExp : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  have hNtop : Tendsto (fun i => exp (t i)*L) U atTop := hExp.atTop_mul_const hL
  filter_upwards [(hNtop.const_mul_atTop hK₁').eventually hI,
    (hNtop.const_mul_atTop hK₂').eventually hI,
    (hNtop.const_mul_atTop hK₃').eventually hT] with i hi₁ hi₂ hi₃
  let N := exp (t i)*L
  let r₁ := K₁*N
  let r₂ := K₂*N
  let r₃ := K₃*N
  have hN : 0 < N := mul_pos (exp_pos _) hL
  have hr₃ : 0 < r₃ := mul_pos hK₃' hN
  let P := A i
  have hp (x) (hx : x ∈ P) : ‖position (ω i) x‖ ≤ N := hA i x hx
  obtain ⟨M,hM⟩ := exists_nat_gt (3*r₃+r₂+2)
  filter_upwards [Plane.Limit.eventually_layer P,
    hi₁ (ω i) (hω i),hi₂ (ω i) (hω i),Arm.Opening.Guard.window_bound hν (box M) hδ]
    with n hP hn₁ hn₂ hn₃
  refine ⟨hP,?_⟩
  intro Q hQ hfar
  have hq (x) (hx : x ∈ Q) : 3*r₃+r₂ < ‖position (ω i) x‖ := by
    have he : exp (t i)*R = 3*r₃+r₂+2*N := by dsimp only [R,r₃,r₂,N]; ring
    have hx' := hfar x hx
    rw [he] at hx'
    linarith only [hx',hN]
  let C := Contact.collar n (ω i) r₁ P
  let W := (Plane.layer n).filter fun x => ‖position (ω i) x‖ < 3*r₃
  let D := Contact.collar n (ω i) r₂ W
  have hW : W ⊆ Plane.layer n := Finset.filter_subset _ _
  have hWP (x) (hx : x ∈ W) : ‖position (ω i) x‖ ≤ 3*r₃ := (Finset.mem_filter.mp hx).2.le
  have hr₁ : N ≤ r₁ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁ hN.le
  have hr₁₃ : N+r₁ ≤ r₃ := by
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hK₃ hN.le
  have hr₃₂ : 3*r₃ ≤ r₂ := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK₂ hN.le
  have hpW : P ⊆ W := fun x hx => Finset.mem_filter.mpr ⟨hP hx,by
    linarith only [hp x hx,hr₁₃,hr₁,hN,hr₃]⟩
  have hCp (x) (hx : x ∈ C) : ‖position (ω i) x‖ ≤ N+r₁ := collar_norm hp hx
  have hcW : C ⊆ W := fun x hx => Finset.mem_filter.mpr ⟨Contact.collar_subset _ _ _ _ hx,by
    linarith only [hCp x hx,hr₁₃,hr₃]⟩
  have hDp (x) (hx : x ∈ D) : ‖position (ω i) x‖ ≤ 3*r₃+r₂ := collar_norm hWP hx
  have hPC : Disjoint P C := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2.1 hx
  have hWD : Disjoint W D := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2.1 hx
  have hWQ : Disjoint W Q := Finset.disjoint_left.mpr fun x hx hy => by
    linarith only [hWP x hx,hq x hy,(show 0 ≤ r₂ from mul_nonneg hK₂'.le hN.le)]
  have hDQ : Disjoint D Q := Finset.disjoint_left.mpr fun x hx hy => (hq x hy).not_ge (hDp x hx)
  have h₂ : Plane.record n C P ≤ δ := by
    apply hn₁ C P (Contact.collar_subset _ _ _ _) (Contact.target_subset_sdiff hP)
    · intro x hx
      apply column_of_norm (hp x hx)
      · change N ≤ w*r₁
        simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (width_bound (b := 1) hw) hN.le
      · change N ≤ 2*r₁
        linarith only [hr₁,hN]
    intro x hx y hy hxy
    change ‖position (ω i) x - position (ω i) y‖ ≤ 1*r₁ at hxy
    exact Contact.near_target hx hy (by simpa only [one_mul] using hxy)
  have h₄ : Plane.record n D W ≤ δ := by
    apply hn₂ D W (Contact.collar_subset _ _ _ _) (Contact.target_subset_sdiff hW)
    · intro x hx
      apply column_of_norm (hWP x hx)
      · change 3*r₃ ≤ w*r₂
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (width_bound (b := 3*K₃) hw) hN.le
      · change 3*r₃ ≤ 2*r₂
        linarith only [hr₃₂,hr₃]
    intro x hx y hy hxy
    change ‖position (ω i) x - position (ω i) y‖ ≤ 1*r₂ at hxy
    exact Contact.near_target hx hy (by simpa only [one_mul] using hxy)
  have hCD : ∀ x ∈ Prior.flat C, ∀ y ∈ Prior.flat D, 1*r₃ ≤ ‖x-y‖ := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Arm.Opening.Guard.flat_mem.mp hx
    obtain ⟨b,hb,rfl⟩ := Arm.Opening.Guard.flat_mem.mp hy
    have hb' : 3*r₃ ≤ ‖position (ω i) b‖ := by
      by_contra! h
      exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mpr
        ⟨Contact.collar_subset _ _ _ _ hb,h⟩)
    have ht := dist_triangle (position (ω i) b) (position (ω i) a) 0
    simp only [dist_eq_norm,sub_zero] at ht
    rw [norm_sub_rev] at ht
    have hg := Arm.Opening.Guard.spot_le (ω i) (Plane.place a) (Plane.place b)
    rw [Arm.Opening.Guard.spot_place,Arm.Opening.Guard.spot_place] at hg
    linarith only [ht,hg,hb',hCp a ha,hr₁₃]
  have hthin := hi₃ (ω i) (hω i) (Prior.flat C) (Prior.flat D) (Arm.Opening.Guard.flat_flat C)
    (fun x hx => by
      obtain ⟨a,ha,rfl⟩ := Arm.Opening.Guard.flat_mem.mp hx
      rw [Arm.Opening.Guard.spot_place]
      apply column_of_norm (hCp a ha)
      · change N+r₁ ≤ v*r₃
        simpa only [mul_assoc,add_mul,one_mul] using
          mul_le_mul_of_nonneg_right (width_bound (b := 1+K₁) hv) hN.le
      · change N+r₁ ≤ 2*r₃
        linarith only [hr₁₃,hr₃]) hCD
  have hbox {A : Finset Sweep.Site}
      (hA : ∀ x ∈ A, ‖position (ω i) x‖ ≤ 3*r₃+r₂) : Prior.flat A ⊆ box M := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Arm.Opening.Guard.flat_mem.mp hx
    apply Arm.Opening.Guard.mem_box.mpr
    apply le_trans (Arm.Opening.Guard.bounded (hω i) (by rfl) ?_) hM.le
    rw [Arm.Opening.Guard.spot_place]
    exact hA a ha
  have hclass := hn₃ ∅ (Finset.empty_subset _) (Prior.flat C)
    (hbox fun x hx => by linarith only [hCp x hx,hr₁₃,hr₃,hr₃₂]) (Prior.flat D) (hbox hDp)
  have hread := Arm.Opening.Guard.readings n ∅ P Q C D W (Finset.empty_subset _)
    hpW hcW (by simpa using hW) (by simpa using Contact.collar_subset n (ω i) r₂ W)
    (by simpa using hQ) hPC hWD hWQ hDQ
  have hempty : Prior.flat ∅ = ∅ := Finset.image_empty _
  simp only [Finset.empty_union,hempty] at hread
  have hclass' : Prior.cmi (Plane.sample n) ∅ (Prior.flat C) (Prior.flat D) ≤ δ+δ :=
    hclass.trans (add_le_add hthin le_rfl)
  have hsum : 5*δ = ε := by unfold δ; ring
  exact ⟨hWQ.mono_left hpW, hread.trans (by linarith only [hclass',h₂,h₄,hsum])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
