module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Dominate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive gain estimate in a weak-field block, uniform in the
size of the lattice, the exterior observation and the field outside
the block. The initial observations inside the block must be sparse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config)
open Equator.Prior.Sheet (Thin Tame cube_mono window)
open Equator.Window.Ramp (neighbor_ball)
open Sphere.Probe.Box (pair)
open Turn (ensemble tilted)
open Block (energy local_pair)

variable {ν : ProbabilityMeasure Config} {Q : ℝ}

private theorem adjacent {I : Finset Site} {x y : Site} (hx : x ∈ I)
    (h : Equator.Prior.Adjacent x y) : y ∈ neighborhood I := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact (endpoints_mem (mem_incident.mpr (Or.inl hx) : (x,i) ∈ incidentBonds I)).2
  exact (endpoints_mem (mem_incident.mpr (Or.inr hx) : (y,i) ∈ incidentBonds I)).1

theorem single (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 ≤ Q) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 ≤ C ∧
    ∀ {R : ℕ} {c : Site} {Λ J P T : Finset Site} {f : ↥Λ → ℝ} {m : ℝ},
      0 < R → 0 ≤ f → 0 ≤ m → energy ν m (80*R) ≤ 1 → move c (box (40*R)) ⊆ Λ →
      (∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → f i ≤ m) →
      J ⊆ Λ → Thin (J ∩ move c (box (4*R))) Q → P ⊆ move c (box R) → Disjoint P J →
      T ⊆ Λ → Disjoint T (move c (box (4*R))) →
      Tame (ensemble (tilted f)).toMeasure (gain (tilted f) J P T) C δ := by
  obtain ⟨p,B,hp,hp',hB,h⟩ := reference_moment hν hQ
  let s := Real.sqrt p
  let t := Real.conjExponent s
  have hs : 1 < s := by
    unfold s
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hp
  have hs' : s ≤ 2 := (Real.sqrt_le_iff).mpr ⟨zero_le_two,by linarith only [hp']⟩
  have ht : s.HolderConjugate t := Real.HolderConjugate.conjExponent hs
  have hs₀ := zero_lt_one.trans hs
  have hδ : 0 < 1-1/s := sub_pos.mpr ((div_lt_one hs₀).mpr hs)
  have hδ' : 1-1/s ≤ 1/2 := by linarith only [one_div_le_one_div_of_le hs₀ hs']
  refine ⟨1-1/s,B + Real.exp (t^2) + 1 + (2*Real.exp (2^2)+1)+2+2+2+2+2,
    hδ,hδ',by positivity,?_⟩
  intro R c Λ J P T f m hR hf hm he hΛ hw hj hJ hP hd ht' hT
  let I := move c (box (4*R))
  let D := move c (box (40*R))
  let S := window c R \ I
  let E := Λ \ I
  let a := fun i : ↥Λ => if i.val ∈ D then 0 else f i
  let b := fun i : ↥Λ => if i.val ∈ D then f i else 0
  have ha : 0 ≤ a := fun i => ite_nonneg le_rfl (hf i)
  have hb : 0 ≤ b := fun i => ite_nonneg (hf i) le_rfl
  have hz : ∀ i : ↥Λ, i.val ∈ D → a i = 0 := fun _ h => ite_eq_left h
  have hab : a + b = f := by
    funext i
    by_cases hx : i.val ∈ D <;> simp [a,b,hx]
  have h₁ : pair 0 b b ≤ 1 := by
    rw [show 80*R = 2*(40*R) by omega] at he
    exact (local_pair (c := c) hν hm hb (fun i h => (ite_eq_left h).trans_le (hw i h))
      fun _ h => ite_eq_right h).trans he
  have hin : neighborhood I ⊆ window c R :=
    (neighbor_ball c (4*R)).trans (cube_mono (by omega))
  have hu : window c R ⊆ D := cube_mono (by omega)
  have hsE : S ⊆ E := sdiff_subset_sdiff (hu.trans hΛ) (Subset.refl _)
  have hpI : P ⊆ I := hP.trans (cube_mono (by omega))
  have hI : I ⊆ Λ := (cube_mono (by omega : 4*R ≤ 40*R)).trans hΛ
  have hs : Nonempty (Cut.Factors (free D).f I S) := by
    apply Cut.tilted_split
    intro x hx y _ hxy
    by_cases hy : y ∈ I
    · exact mem_union_left _ hy
    exact mem_union_right _ (mem_sdiff.mpr ⟨hin (adjacent hx hxy),hy⟩)
  obtain ⟨hr⟩ := hs
  have h₂ := h hR ha hz hΛ inter_subset_right hJ hP (hd.mono_right inter_subset_left)
  have h₃ : s*s = p := Real.mul_self_sqrt (zero_le_one.trans hp.le)
  rw [← h₃] at h₂
  have hc := transfer (gain_continuous (free D) (J ∩ I) P S) (continuous_tilt a b)
    (tilt_law a b) hs ht h₂ (tilt_exp ha hb h₁ ht.symm.nonneg)
  have hv := (tilt_tame ha hb h₁).mono le_rfl (by positivity) hδ' hδ
  rw [← hab]
  refine compare hr hsE disjoint_sdiff (erased (hin.trans hu) hΛ hz) hpI
    (sdiff_subset_sdiff hj (Subset.refl _)) (subset_sdiff.mpr ⟨ht',hT⟩)
    (union_subset (union_subset hj (hpI.trans hI)) sdiff_subset) (tilt_ratio a b) hδ hδ' ?_ hv
  exact tame hs (gain_continuous _ _ _ _) (by positivity) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
