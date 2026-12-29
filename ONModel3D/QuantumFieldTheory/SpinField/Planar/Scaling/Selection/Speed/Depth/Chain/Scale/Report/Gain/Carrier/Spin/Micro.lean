module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averages over shifts of the spin lattice inside one letter cell. Each
shifted input may be replaced by its prediction from a small wall. Near
the center only the letter at the origin sees the wall, near the faces
of the cell no letter does. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset StatisticalMechanics NonGaussian
open Critical Stress.Fixed
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A] {U : Sensor Ω A} {ν : ProbabilityMeasure Ω} {ℓ s r : ℕ}

/-- Each letter reads a cube inside its own cell with some room. -/
def Inner (U : Sensor Ω A) (ℓ s : ℕ) : Prop :=
  ∀ i a, DependsOn (fun σ => (U.read σ i).mass a) (move (width ℓ • i) (box (ℓ-s)) : Set Site)

theorem outside_of_disjoint (hU : Inner U ℓ s) {Λ : Finset Site} {i : Site}
    (h : Disjoint (move (width ℓ • i) (box (ℓ-s))) Λ) : Outside U Λ i := by
  intro σ η a
  refine hU i a fun x hx => ?_
  exact dite_eq_right (Finset.disjoint_left.mp h hx)

private theorem place {c x : Site} {L : ℕ} : x ∈ move c (box L) ↔ ∀ k, |x k-c k| ≤ (L:ℤ) := by
  rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← mem_box_norm,
    PhaseDiagram.Pressure.box_mem_iff]
  simp only [Pi.sub_apply,abs_le]

private theorem place_zero {x : Site} {L : ℕ} : x ∈ box L ↔ ∀ k, |x k| ≤ (L:ℤ) := by
  rw [PhaseDiagram.Pressure.box_mem_iff]
  simp only [abs_le]

private theorem far {i v : Site} (hi : i ≠ 0) (hr : r ≤ s) (hr₀ : 0 < r) (hs : s ≤ ℓ)
    (hv : v ∈ box ℓ) : Disjoint (move (width ℓ • i) (box (ℓ-s))) (move v (box (r-1))) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨k,hk⟩ : ∃ k, i k ≠ 0 := by
    by_contra! hh
    exact hi (funext hh)
  have h₁ := place.mp hx k
  have h₂ := place.mp hx' k
  have h₃ := place_zero.mp hv k
  have h₄ : (width ℓ • i) k = (2*ℓ+1:ℤ)*i k := by
    simp only [Pi.smul_apply,nsmul_eq_mul,width]
    push_cast
    ring
  rw [h₄] at h₁
  have h₅ : 1 ≤ |i k| := Int.one_le_abs hk
  have h₆ : |(2*ℓ+1:ℤ)*i k| = (2*ℓ+1)*|i k| := by
    rw [abs_mul,abs_of_nonneg (by omega)]
  have h₇ : (2*ℓ+1:ℤ) ≤ (2*ℓ+1)*|i k| := le_mul_of_one_le_right (by omega) h₅
  have h₈ : |(2*ℓ+1:ℤ)*i k| ≤ |x k-(2*ℓ+1)*i k|+|x k-v k|+|v k| := by
    have := abs_sub_abs_le_abs_sub ((2*ℓ+1:ℤ)*i k) (x k)
    have h₉ := abs_sub_comm ((2*ℓ+1:ℤ)*i k) (x k)
    have h₁₀ : |x k| ≤ |x k-v k|+|v k| := by simpa using abs_add_le (x k-v k) (v k)
    linarith
  have h₁₁ : ((ℓ-s:ℕ):ℤ) = ℓ-s := by omega
  have h₁₂ : ((r-1:ℕ):ℤ) = r-1 := by omega
  rw [h₁₁] at h₁
  rw [h₁₂] at h₂
  rw [h₆] at h₈
  linarith

private theorem near_face {v : Site} (hr : 2*r ≤ s) (hr₀ : 0 < r) (hs : s ≤ ℓ)
    (hv : v ∉ box (ℓ-r)) :
    Disjoint (move (width ℓ • (0:Site)) (box (ℓ-s))) (move v (box (r-1))) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => hv (place_zero.mpr fun k => ?_)
  have h₁ := place.mp hx k
  have h₂ := place.mp hx' k
  rw [smul_zero,Pi.zero_apply,sub_zero] at h₁
  have h₃ : |v k| ≤ |x k-v k|+|x k| := by
    have := abs_sub (x k) (x k-v k)
    rw [sub_sub_cancel] at this
    linarith
  have h₄ : ((ℓ-s:ℕ):ℤ) = ℓ-s := by omega
  have h₅ : ((r-1:ℕ):ℤ) = r-1 := by omega
  have h₆ : ((ℓ-r:ℕ):ℤ) = ℓ-r := by omega
  rw [h₄] at h₁
  rw [h₅] at h₂
  rw [h₆]
  have h₇ : (2*r:ℤ) ≤ s := by exact_mod_cast hr
  linarith

theorem Inner.away (hU : Inner U ℓ s) (hr : 2*r ≤ s) (hr₀ : 0 < r) (hs : s ≤ ℓ) {v : Site}
    (hv : v ∈ box ℓ) : ∀ i ≠ 0, Outside U (move v (box (r-1))) i :=
  fun _ hi => outside_of_disjoint hU (far hi (by omega) hr₀ hs hv)

theorem Inner.unseen (hU : Inner U ℓ s) (hr : 2*r ≤ s) (hr₀ : 0 < r) (hs : s ≤ ℓ) {v : Site}
    (hv : v ∈ box ℓ) (hv' : v ∉ box (ℓ-r)) : ∀ i, Outside U (move v (box (r-1))) i := by
  intro i
  by_cases hi : i = 0
  · subst hi
    exact outside_of_disjoint hU (near_face hr hr₀ hs hv')
  · exact hU.away hr hr₀ hs hv i hi

/-- The prediction of a local input from the wall of a small cube. -/
def fromWall (r : ℕ) (X : Ω → ℝ) : Ω → ℝ := gibbsAverage (box (r-1)) X

/-- The private change caused by one shifted wall prediction. -/
def shiftChange (U : Sensor Ω A) (c : Law A) (ℓ r : ℕ) (X : Ω → ℝ) (v : Site) (σ : Ω) (a : A) : ℝ :=
  if v ∈ box (ℓ-r) then
    ((U.read σ 0).mass a-c.mass a)*(X (θ v σ)-fromWall r X (θ v σ)) else 0

theorem shift_bounded {X : Ω → ℝ} (hX : IsBoundedObservable X) (v : Site) :
    IsBoundedObservable fun σ => X (θ v σ) :=
  ⟨hX.1.comp (continuous_shift v).measurable,hX.2.choose,fun _ => hX.2.choose_spec _⟩

theorem read_bounded (U : Sensor Ω A) (i : Site) (a : A) :
    IsBoundedObservable fun σ => (U.read σ i).mass a :=
  ⟨U.measurable i a,1,fun σ => (abs_of_pos ((U.read σ i).positive a)).trans_le ((U.read σ i).le_one a)⟩

theorem shiftChange_bounded (U : Sensor Ω A) (c : Law A) (ℓ r : ℕ) {X : Ω → ℝ}
    (hX : IsBoundedObservable X) (v : Site) (a : A) :
    IsBoundedObservable fun σ => shiftChange U c ℓ r X v σ a := by
  unfold shiftChange
  split_ifs
  · exact ((read_bounded U 0 a).sub (.of_continuous continuous_const)).mul
      ((shift_bounded hX v).sub (shift_bounded (hX.gibbsAverage _) v))
  · exact .of_continuous continuous_const

theorem shiftChange_zero (U : Sensor Ω A) (c : Law A) (ℓ r : ℕ) (X : Ω → ℝ) (v : Site) (σ : Ω) :
    ∑ a, shiftChange U c ℓ r X v σ a = 0 := by
  unfold shiftChange
  split_ifs
  · rw [← sum_mul,sum_sub_distrib,(U.read σ 0).total,c.total,sub_self,zero_mul]
  · exact sum_const_zero

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A} {F : Hilbert q}

/-- One shifted input inside the cell. -/
theorem Reads.wall_one {X : Ω → ℝ} (hg : IsGibbsState betaChi ν) (hU : Inner U ℓ s)
    (hr : 2*r ≤ s) (hr₀ : 0 < r) (hs : s ≤ ℓ) (c : Law A) (hX : IsBoundedObservable X)
    {v : Site} (hv : v ∈ box ℓ) :
    Reads U ν (0 : Hilbert q) (fun σ => fromWall r X (θ v σ)-X (θ v σ))
      (shiftChange U c ℓ r X v) := by
  have hXv := shift_bounded hX v
  have hG := shift_bounded (hX.gibbsAverage (box (r-1))) v
  have he : gibbsAverage (move v (box (r-1))) (fun σ => X (θ v σ)) =
      fun σ => fromWall r X (θ v σ) := (gibbsAverage_shift hX.1 v (box (r-1))).symm
  have hz : ∀ a : A, IsBoundedObservable fun _ : Ω => (0:ℝ) := fun _ => .of_continuous continuous_const
  intro S x
  have hW := shiftChange_bounded U c ℓ r hX v
  have hb : Bounded (A := A) (fun σ => X (θ v σ)) (fun _ _ => 0) := ⟨hXv,hz⟩
  have hb' : Bounded (fun σ => fromWall r X (θ v σ)) (shiftChange U c ℓ r X v) := ⟨hG,hW⟩
  have hsame : ∫ σ, score U (fun σ => X (θ v σ)) (fun _ _ => 0) S x σ ∂ν.toMeasure =
      ∫ σ, score U (fun σ => fromWall r X (θ v σ)) (shiftChange U c ℓ r X v) S x σ ∂ν.toMeasure := by
    by_cases hv' : v ∈ box (ℓ-r)
    · rw [score_average hg hXv hz (hU.away hr hr₀ hs hv) c S x,he]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      refine congrArg (fun V => score U (fun σ => fromWall r X (θ v σ)) V S x σ) ?_
      funext σ a
      rw [shiftChange,ite_eq_left hv',zero_add]
    · rw [score_unseen hg hXv hz (hU.unseen hr hr₀ hs hv hv') S x,he]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      refine congrArg (fun V => score U (fun σ => fromWall r X (θ v σ)) V S x σ) ?_
      funext σ a
      rw [shiftChange,ite_eq_right hv']
  rw [inner_zero_right,← sub_eq_zero.mpr hsame.symm,
    ← integral_sub (hb'.score_integrable S x) (hb.score_integrable S x)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hm : mark U (fun (_ : Ω) (_ : A) => (0:ℝ)) S x 0 σ = 0 := by
    unfold mark
    split_ifs <;> simp
  change score U _ _ S x σ-score U _ _ S x σ = score U _ _ S x σ
  simp only [score,hm]
  ring

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The interior of the cell of the origin is read by no other letter. -/
theorem Inner.own (hU : Inner U ℓ s) (hs : s ≤ ℓ) (hs₀ : 0 < s) :
    ∀ i ≠ 0, Outside U (box (ℓ-1)) i := by
  intro i hi
  refine outside_of_disjoint hU (Finset.disjoint_left.mpr fun x hx hx' => ?_)
  obtain ⟨k,hk⟩ : ∃ k, i k ≠ 0 := by
    by_contra! hh
    exact hi (funext hh)
  have h₁ := place.mp hx k
  have h₂ := place_zero.mp hx' k
  have h₄ : (width ℓ • i) k = (2*ℓ+1:ℤ)*i k := by
    simp only [Pi.smul_apply,nsmul_eq_mul,width]
    push_cast
    ring
  rw [h₄] at h₁
  have h₅ : (2*ℓ+1:ℤ) ≤ |(2*ℓ+1:ℤ)*i k| := by
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2*ℓ+1 by omega)]
    exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hk)
  have h₆ : |(2*ℓ+1:ℤ)*i k| ≤ |x k-(2*ℓ+1)*i k|+|x k| := by
    have := abs_sub (x k) (x k-(2*ℓ+1)*i k)
    rw [sub_sub_cancel] at this
    linarith
  have h₇ : ((ℓ-s:ℕ):ℤ) = ℓ-s := by omega
  have h₈ : ((ℓ-1:ℕ):ℤ) = ℓ-1 := by omega
  rw [h₇] at h₁
  rw [h₈] at h₂
  have h₉ : (0:ℤ) < s := by exact_mod_cast hs₀
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
