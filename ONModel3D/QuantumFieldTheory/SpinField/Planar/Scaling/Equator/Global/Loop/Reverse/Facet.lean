module

public import UniqueCFT.Geometry.Polygon.Cycle
public import UniqueCFT.Entropy.Loop.ForceHalfDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A partial side extension is a single translation sweep. At its exposed
midpoint, the rounded face contains a lower half disk in the moving frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Polygon

variable {n k : ℕ} {l r h : ℝ} {a : Circle} {j : Fin n} {L T : Fin n → ℝ}

private theorem coordinate (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    centerMap n (y + Pi.single j s) = centerMap n y + s • edgeVector n j := by
  rw [map_add]
  congr 1
  rw [centerMap_apply,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · exact fun i _ hi => by rw [Pi.single_eq_of_ne hi,zero_smul]
  simp

private theorem grow (hl : 0 ≤ L j) (hh : 0 ≤ h) (he : T j = L j + h)
    (ho : ∀ i, i ≠ j → T i = L i) (ha : (a:ℂ) = -edgeVector n j) (z : ℂ) (r : ℝ) :
    z ∈ body T r ↔ ∃ s ∈ Icc 0 h, z - s • (a:ℂ) ∈ body L r := by
  have hd (s : ℝ) (y : Fin n → ℝ) : dist (z - s • (a:ℂ)) (centerMap n y) =
      dist z (centerMap n (y + Pi.single j (-s))) := by
    rw [coordinate,ha,smul_neg,neg_smul,dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  constructor
  · rw [mem_body]
    rintro ⟨_,⟨y,hy,rfl⟩,hz⟩
    let s := max 0 (-L j-y j)
    have hj : -T j ≤ y j ∧ y j ≤ 0 := ⟨hy.1 j,hy.2 j⟩
    have hs : s ∈ Icc 0 h :=
      ⟨le_max_left _ _,max_le hh (by linarith only [hj.1,he])⟩
    let u := y + Pi.single j s
    have hu (i : Fin n) : -L i ≤ u i ∧ u i ≤ 0 := by
      by_cases hi : i = j
      · subst i
        simp only [u,Pi.add_apply,Pi.single_eq_same]
        have hs₀ : s ≤ -y j := max_le (neg_nonneg.mpr hj.2) (by linarith only [hl])
        have hs₁ : -L j - y j ≤ s := le_max_right _ _
        constructor <;> linarith only [hs₀,hs₁]
      simp only [u,Pi.add_apply,Pi.single_eq_of_ne hi,add_zero]
      simpa only [← ho i hi] using (show -T i ≤ y i ∧ y i ≤ 0 from ⟨hy.1 i,hy.2 i⟩)
    refine ⟨s,hs,mem_body.mpr ⟨_,⟨u,⟨fun i => (hu i).1,fun i => (hu i).2⟩,rfl⟩,?_⟩⟩
    rw [hd,coordinate,show centerMap n u = _ from coordinate y j s,neg_smul,add_neg_cancel_right]
    exact hz
  · rintro ⟨s,hs,hz⟩
    obtain ⟨_,⟨y,hy,rfl⟩,hz'⟩ := mem_body.mp hz
    have hu (i : Fin n) : -T i ≤ (y + Pi.single j (-s) : Fin n → ℝ) i ∧ (y + Pi.single j (-s) : Fin n → ℝ) i ≤ 0 := by
      by_cases hi : i = j
      · subst i
        simp only [Pi.add_apply,Pi.single_eq_same,he]
        constructor <;> linarith only [hs.1,hs.2,
          (show -L j ≤ y j from hy.1 j),(show y j ≤ 0 from hy.2 j)]
      simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,ho i hi]
      exact ⟨hy.1 i,hy.2 i⟩
    rw [hd] at hz'
    exact mem_body.mpr ⟨_,⟨_,⟨fun i => (hu i).1,fun i => (hu i).2⟩,rfl⟩,hz'⟩

private theorem face_segment (hL : 0 ≤ L) (hj : L j = l) (ha : (a:ℂ) = -edgeVector n j) :
    ∃ c : ℂ, (∀ d ∈ frame L, ((rotation a).symm d).im ≤ ((rotation a).symm c).im) ∧
      ∀ u : ℝ, |u| ≤ l/2 → c + rotation a (u:ℂ) ∈ frame L := by
  let y (d : ℂ) := ((rotation a).symm d).im
  have hy : Continuous y := Complex.continuous_im.comp (rotation a).symm.continuous
  have h₀ : (0:ℂ) ∈ frame L :=
    ⟨0,⟨neg_nonpos.mpr hL,le_rfl⟩,map_zero _⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hm⟩ := (compact_frame L).exists_isMaxOn ⟨_,h₀⟩ hy.continuousOn
  let c := centerMap n v + (v j + l/2) • (a:ℂ)
  have he (u : ℝ) : rotation a (u:ℂ) = u • (a:ℂ) := by
    rw [rotation_apply,Complex.real_smul,mul_comm]
  refine ⟨c,?_,?_⟩
  · intro d hd
    have hu := hm hd
    unfold c
    rw [← he,map_add,LinearIsometryEquiv.symm_apply_apply,Complex.add_im,Complex.ofReal_im,add_zero]
    exact hu
  intro u hu
  let s := -(v j + l/2+u)
  have heq : centerMap n (v + Pi.single j s) = c + rotation a (u:ℂ) := by
    unfold c s
    rw [coordinate,he,add_assoc (centerMap n v),← add_smul,ha,smul_neg,neg_smul]
  refine ⟨v + Pi.single j s,?_,heq⟩
  have hs (i : Fin n) : -L i ≤ (v + Pi.single j s : Fin n → ℝ) i ∧ (v + Pi.single j s : Fin n → ℝ) i ≤ 0 := by
    by_cases hi : i = j
    · subst i
      simp only [Pi.add_apply,Pi.single_eq_same,hj,s]
      constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
    simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero]
    exact ⟨hv.1 i,hv.2 i⟩
  exact ⟨fun i => (hs i).1,fun i => (hs i).2⟩

private theorem rounded_support (hl : 0 < l) (hr : l ≤ r) (hL : 0 ≤ L)
    (hj : L j = l) (ha : (a:ℂ) = -edgeVector n j) :
    ∃ x : ℂ, (∀ z ∈ body L r, ((rotation a).symm (z-x)).im < 0) ∧
      (∀ w ∈ Step.halfDisk (l/4), rotation a w + x ∈ body L r) := by
  obtain ⟨c,hu,hc⟩ := face_segment hL hj ha
  let p := r • Complex.I
  refine ⟨c + rotation a p,?_,?_⟩
  · intro z hz
    obtain ⟨d,hd,hdz⟩ := mem_body.mp hz
    rw [dist_eq_norm,← (rotation a).symm.norm_map (z-d)] at hdz
    have h := (Complex.im_le_norm _).trans_lt hdz
    rw [map_sub,Complex.sub_im] at h
    rw [map_sub,map_add,LinearIsometryEquiv.symm_apply_apply,Complex.sub_im,Complex.add_im]
    have hp : p.im = r := by simp [p]
    linarith only [h,hu d hd,hp]
  intro w hw
  have hv : ‖w‖ < l/4 := by simpa only [Metric.mem_ball,dist_zero_right] using hw.1
  have hx := (Complex.abs_re_le_norm w).trans_lt hv
  have hy := (Complex.abs_im_le_norm w).trans_lt hv
  refine mem_body.mpr ⟨_,hc w.re (by linarith only [hx,hl]),?_⟩
  rw [dist_eq_norm,show rotation a w + (c + rotation a p) - (c + rotation a ↑w.re) =
    rotation a (w + p - ↑w.re) by rw [map_sub,map_add]; abel,
    LinearIsometryEquiv.norm_map]
  have he : w + p - ↑w.re = (w.im + r) • Complex.I := by
    unfold p
    apply Complex.ext <;> simp
  have hneg : w.im < 0 := hw.2
  have hpos : 0 ≤ w.im + r := by linarith only [(abs_lt.mp hy).1,hl,hr]
  rw [he,norm_smul,Real.norm_of_nonneg hpos,Complex.norm_I,mul_one]
  linarith only [hneg]

theorem facet (hn : 2 ≤ n) (hl : 0 < l) (hr : l ≤ r) (hh : 0 ≤ h) (hk : k+1 < n) :
    let A := partialBody n k l h r
    let B := partialBody n (k+1) l h r
    ∃ (a : Circle) (x : ℂ), (a:ℂ).im < 0 ∧
      (∀ z : ℂ, z ∈ B ↔ ∃ s ∈ Icc 0 h, z - s • (a:ℂ) ∈ A) ∧
      (∀ z ∈ A, ((rotation a).symm (z-x)).im < 0) ∧
      (∀ w ∈ Step.halfDisk (l/4), rotation a w + x ∈ A) := by
  let j : Fin n := ⟨n-k-1,by omega⟩
  let a := -Circle.exp ((j:ℝ) * turn n)
  have ha : (a:ℂ) = -edgeVector n j := by rw [edge_exp]; rfl
  have hu : (a:ℂ).im < 0 := by
    rw [ha,Complex.neg_im,edgeVector_im,neg_lt_zero]
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (Nat.cast_pos.mpr (show 0 < j.val by unfold j; simp; omega))
        (turn_pos (by omega))
    exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.isLt) (turn_pos (by omega))).trans_eq
      (turn_mul (by omega))
  have hL : 0 ≤ sideTable n k l h := by
    intro i
    change 0 ≤ sideTable n k l h i
    rw [sideTable]
    split <;> linarith
  have hj : sideTable n k l h j = l := by
    have hsmall : k+j.val < n := by unfold j; simp; omega
    simp only [sideTable,hsmall,ite_true]
  have hj' : sideTable n (k+1) l h j = l+h := by
    have hbig : ¬ k+1+j.val < n := by unfold j; simp; omega
    simp only [sideTable,hbig,ite_false]
  have ho (i : Fin n) (hi : i ≠ j) : sideTable n (k+1) l h i = sideTable n k l h i := by
    have hu' : i.val ≠ n-k-1 := fun he => hi (Fin.ext he)
    simp only [sideTable]
    simp only [show (k + 1 + i.val < n) ↔ k + i.val < n by omega]
  obtain ⟨x,hx,hx'⟩ := rounded_support hl hr hL hj ha
  exact ⟨a,x,hu,fun z => grow (hL j) hh (hj'.trans (congrArg (· + h) hj.symm)) ho ha z r,hx,hx'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
