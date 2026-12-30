module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Plane.Pair
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The averaged reading of a cell as a mean over parameters. The position
in time and the lateral position of the cell use different coordinates of
the parameters, so the two means can be taken independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain.Carrier (corner start reading)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m : ℕ} {t : Fin 3}

/-- Orientation, rounding and three shifts of the cell. -/
@[expose] def Place (m : ℕ) : Type := (Fin 3 → Bool) × (Fin 3 → Bool) × ↥(box m) × ↥(box m) × ↥(box m)

noncomputable instance (m : ℕ) : Fintype (Place m) := inferInstanceAs (Fintype ((Fin 3 → Bool) × (Fin 3 → Bool) × _ × _ × _))

@[expose] def Place.base (q : Place m) : Site := start m q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- The averaged reading as a continuous function. -/
@[expose] noncomputable def readingMap (m : ℕ) : C(Ω,ℝ) :=
  (Fintype.card (Place m) : ℝ)⁻¹ • ∑ q : Place m, cornerMap (2*m+1) q.1 q.base

theorem place_card (m : ℕ) : Fintype.card (Place m) = 64 * (box m).card^3 := by
  have h : Fintype.card (Place m) = Fintype.card ((Fin 3 → Bool) × (Fin 3 → Bool) × ↥(box m) × ↥(box m) × ↥(box m)) := rfl
  rw [h]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
  ring

theorem place_pos (m : ℕ) : (0:ℝ) < Fintype.card (Place m) := by
  have h : 0 < (box m).card := card_pos.mpr ⟨0,mem_box_iff.mpr fun i => by simp⟩
  rw [place_card]
  positivity

theorem readingMap_apply (m : ℕ) (σ : Ω) : readingMap m σ = reading m σ := by
  rw [readingMap,ContinuousMap.smul_apply,ContinuousMap.sum_apply,place_card,reading,smul_eq_mul]
  push_cast
  refine congrArg _ ?_
  have h (f : (Fin 3 → Bool) × (Fin 3 → Bool) × ↥(box m) × ↥(box m) × ↥(box m) → ℝ) :
      ∑ q : Place m, f q = ∑ e, ∑ g, ∑ u, ∑ v, ∑ w, f (e,g,u,v,w) := by
    refine Eq.trans (show _ = ∑ q, f q from rfl) ?_
    simp only [Fintype.sum_prod_type]
  exact h fun q => corner (2*m+1) q.1 (start m q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) σ

private def blend {A : Type*} (t : Fin 3) (a b : Fin 3 → A) : Fin 3 → A := fun j => if j = t then a j else b j

private theorem blend_box {a b : Site} (t : Fin 3) (ha : a ∈ box m) (hb : b ∈ box m) : blend t a b ∈ box m := by
  rw [mem_box_iff] at *
  intro i
  unfold blend
  split
  · exact ha i
  · exact hb i

/-- Time coordinate from the first place, the others from the second. -/
private def mix (t : Fin 3) (q r : Place m) : Place m :=
  (blend t q.1 r.1,blend t q.2.1 r.2.1,⟨blend t q.2.2.1.val r.2.2.1.val,blend_box t q.2.2.1.property r.2.2.1.property⟩,
    ⟨blend t q.2.2.2.1.val r.2.2.2.1.val,blend_box t q.2.2.2.1.property r.2.2.2.1.property⟩,
    ⟨blend t q.2.2.2.2.val r.2.2.2.2.val,blend_box t q.2.2.2.2.property r.2.2.2.2.property⟩)

private theorem blend_blend {A : Type*} (t : Fin 3) (a b : Fin 3 → A) : blend t (blend t a b) (blend t b a) = a := by
  funext j
  unfold blend
  split <;> rfl

private theorem mix_mix (t : Fin 3) (q r : Place m) : mix t (mix t q r) (mix t r q) = q := by
  obtain ⟨e,g,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := q
  simp only [mix,blend_blend]
  rfl

private theorem base_mix (t : Fin 3) (q r : Place m) (j : Fin 3) : (mix t q r).base j = if j = t then q.base j else r.base j := by
  simp only [Place.base,start,mix,blend]
  split <;> rfl

private theorem apart_axes (t : Fin 3) : t+1 ≠ t ∧ t+2 ≠ t := by revert t; decide

/-- Lateral position of a place. -/
@[expose] def Place.side (t : Fin 3) (q : Place m) : Site := aside t (2*m+1) q.1 q.base

private theorem side_mix (t : Fin 3) (q r : Place m) : (mix t q r).side t = r.side t := by
  have h (e : Fin 3 → Bool) (f : Fin 3 → Bool) : blend t e f (t+1) = f (t+1) ∧ blend t e f (t+2) = f (t+2) := by
    simp only [blend,ite_eq_right (apart_axes t).1,ite_eq_right (apart_axes t).2,and_self]
  have h' : (mix t q r).1 = blend t q.1 r.1 := rfl
  simp only [Place.side,aside,base_mix,h',(h q.1 r.1).1,(h q.1 r.1).2,ite_eq_right (apart_axes t).1,ite_eq_right (apart_axes t).2]

/-- Independence of the time position and the lateral position. -/
theorem separate {G : Type*} [AddCommGroup G] [Module ℝ G] (t : Fin 3) (A : ℤ → Site → G) :
    (Fintype.card (Place m) : ℝ)⁻¹ • ∑ q : Place m, A (q.base t) (q.side t) =
      ∑ q : Place m, (Fintype.card (Place m) : ℝ)⁻¹ • ((Fintype.card (Place m) : ℝ)⁻¹ • ∑ r : Place m, A (q.base t) (r.side t)) := by
  let J : Place m × Place m ≃ Place m × Place m := ⟨fun p => (mix t p.1 p.2,mix t p.2 p.1),fun p => (mix t p.1 p.2,mix t p.2 p.1),
    fun p => Prod.ext (mix_mix ..) (mix_mix ..),fun p => Prod.ext (mix_mix ..) (mix_mix ..)⟩
  have h : ∑ p : Place m × Place m, A (p.1.base t) (p.2.side t) = ∑ p : Place m × Place m, A (p.1.base t) (p.1.side t) := by
    rw [← J.sum_comp fun p => A (p.1.base t) (p.1.side t)]
    refine sum_congr rfl fun p _ => ?_
    change _ = A ((mix t p.1 p.2).base t) ((mix t p.1 p.2).side t)
    rw [side_mix,base_mix,ite_eq_left rfl]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ] at h
  simp only [← smul_sum]
  rw [h,← smul_sum,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (place_pos m).ne']

theorem base_range (q : Place m) (j : Fin 3) : -(4*m+1:ℤ) ≤ q.base j ∧ q.base j ≤ -(4*m+1:ℤ) + 4*(2*m+1 : ℕ) := by
  have h₁ := mem_box_iff.mp q.2.2.1.property j
  have h₂ := mem_box_iff.mp q.2.2.2.1.property j
  have h₃ := mem_box_iff.mp q.2.2.2.2.property j
  simp only [Place.base,start]
  push_cast
  split <;> omega

/-- The reading is the mean of the moved slab readings. -/
theorem reading_small (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ t : Fin 3,
    Small ν t (2*m+1) C (readingMap m - (Fintype.card (Place m) : ℝ)⁻¹ • ∑ q : Place m,
      ((cap ν t (2*m+1) (2*m+1 : ℕ)).comp (Slab.move (along t (q.base t)))).comp (Slab.move (q.side t))) := by
  obtain ⟨C,hC,h⟩ := pair_small hν
  refine ⟨C,hC,?_⟩
  have hs : Tendsto (fun m : ℕ => 2*m+1) atTop atTop := tendsto_atTop_mono (fun m => (by omega : m ≤ 2*m+1)) tendsto_id
  filter_upwards [hs.eventually h] with m hm t
  let N : ℝ := Fintype.card (Place m)
  have hN : 0 < N := place_pos m
  let f (q : Place m) := cornerMap (2*m+1) q.1 q.base
  let f' (q : Place m) := cornerMap (2*m+1) (toggle t q.1) q.base
  let k (q : Place m) := ((cap ν t (2*m+1) (2*m+1 : ℕ)).comp (Slab.move (along t (q.base t)))).comp (Slab.move (q.side t))
  have p (q : Place m) : Small ν t (2*m+1) (|N⁻¹/2| * C) ((N⁻¹/2) • (f q + f' q - (2:ℝ) • k q)) := by
    refine (hm t q.1 q.base ?_).smul _
    have := base_range q t
    rw [abs_le]
    push_cast at this ⊢
    omega
  have hJ : ∑ q, f' q = ∑ q, f q := by
    let J : Place m ≃ Place m := ⟨fun q => (toggle t q.1,q.2),fun q => (toggle t q.1,q.2),
      fun q => Prod.ext (toggle_toggle ..) rfl,fun q => Prod.ext (toggle_toggle ..) rfl⟩
    exact J.sum_comp f
  refine Eq.mp (congrArg₂ (Small ν t (2*m+1)) ?_ ?_) ((Small.sum univ fun q _ => p q).mono (D := C) ?_)
  · rfl
  · rw [← smul_sum,sum_sub_distrib,sum_add_distrib,hJ,← smul_sum]
    change _ = N⁻¹ • (∑ q, f q) - N⁻¹ • ∑ q, k q
    module
  · rw [sum_const,card_univ,nsmul_eq_mul,abs_of_pos (by positivity)]
    have h : N * (N⁻¹/2*C) = C/2 := by field_simp
    exact h.trans_le (half_le_self hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
