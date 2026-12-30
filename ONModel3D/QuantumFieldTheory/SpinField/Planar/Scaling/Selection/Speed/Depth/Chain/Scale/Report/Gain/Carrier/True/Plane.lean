module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Turn
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cut of boxes by one lattice plane, combined over the start box
in the two other directions. It adds up over cells and depends on the
far ends only by moments of order one. The difference of two such cuts
turns the orientation of a corner combination. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

@[expose] def lower (e h : Fin 3 → Bool) (l r t : Site) : Site := fun i => if e i then ends e h l r i else t i
@[expose] def upper (e h : Fin 3 → Bool) (l r t : Site) : Site := fun i => if e i then t i else ends e h l r i

/-- Boxes with the ends p and q in the direction j. -/
@[expose] def band (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q : ℤ) (l r : Site) (σ : Ω) : ℝ :=
  ∑ h with h j = false, sign h*tube (lower e h l r t) (upper e h l r t) j p q σ

/-- The cut of these boxes by the plane x. -/
@[expose] def plate (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q : ℤ) (l r : Site) (x : ℤ) (σ : Ω) : ℝ :=
  band e t j p q l r σ - band e t j p x l r σ - band e t j x q l r σ

theorem logZ_empty (σ : Ω) : logZ ∅ σ = 0 := by
  have hi : incidentBonds (∅ : Finset Site) = ∅ := by
    ext e
    simp [mem_incident]
  have : IsProbabilityMeasure (reference 2 (∅ : Finset Site)) := by unfold reference; infer_instance
  unfold logZ
  simp only [weight_fill,hi,sum_empty,mul_zero,Real.exp_zero,integral_const,probReal_univ,
    smul_eq_mul,mul_one,Real.log_one]

theorem lower_update (e : Fin 3 → Bool) (h : Fin 3 → Bool) (l r t : Site) (j : Fin 3) (b : Bool)
    (x : ℤ) (l' r' t' : ℤ) : update (lower (update e j b) h (update l j l') (update r j r') (update t j t')) j x =
      update (lower e h l r t) j x := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [lower,ends,update_of_ne hi]

theorem upper_update (e : Fin 3 → Bool) (h : Fin 3 → Bool) (l r t : Site) (j : Fin 3) (b : Bool)
    (x : ℤ) (l' r' t' : ℤ) : update (upper (update e j b) h (update l j l') (update r j r') (update t j t')) j x =
      update (upper e h l r t) j x := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [upper,ends,update_of_ne hi]

/-- A band is a corner combination whose start box reaches the far end. -/
theorem band_wedge (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q : ℤ) (l r : Site) (σ : Ω) :
    band e t j p q l r σ =
      wedge (update e j true) (update l j p) (update r j q) (update t j q) σ := by
  rw [wedge_axis _ _ _ _ j]
  refine sum_congr rfl fun h _ => congrArg (sign h*·) ?_
  have hs (x : ℤ) : span (update e j true) (update (ends (update e j true) h (update l j p) (update r j q)) j x)
      (update t j q) = cuboid (update (lower e h l r t) j x) (update (upper e h l r t) j q) := by
    refine congrArg₂ cuboid (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i = j
    · subst i
      simp
    · simp [lower,ends,update_of_ne hi]
    · subst i
      simp
    · simp [upper,ends,update_of_ne hi]
  have he : cuboid (update (lower e h l r t) j q) (update (upper e h l r t) j q) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h₁ := mem_Ioo.mp (Fintype.mem_piFinset.mp hx j)
    rw [update_self,update_self] at h₁
    omega
  rw [update_self,update_self,update_self,ite_eq_left rfl,one_mul,hs,hs,he,logZ_empty,sub_zero]
  rfl

/-- The difference of two cuts turns one far end. -/
theorem turn_plate {e : Fin 3 → Bool} {j : Fin 3} (hj : e j = true) (l r t : Site) (p q : ℤ) (σ : Ω) :
    wedge e l r (update t j q) σ - wedge (update e j false) l r (update t j p) σ =
      plate e t j p q l r (r j) σ - plate e t j p q l r (l j) σ := by
  rw [wedge_axis e _ _ _ j,wedge_axis (update e j false) _ _ _ j]
  unfold plate band
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  have h₁ (x : ℤ) : span e (update (ends e h l r) j x) (update t j q) =
      cuboid (update (lower e h l r t) j x) (update (upper e h l r t) j q) := by
    refine congrArg₂ cuboid (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i = j
    · subst i
      simp [hj]
    · simp [lower,update_of_ne hi]
    · subst i
      simp [hj]
    · simp [upper,update_of_ne hi]
  have h₂ (x : ℤ) : span (update e j false) (update (ends (update e j false) h l r) j x) (update t j p) =
      cuboid (update (lower e h l r t) j p) (update (upper e h l r t) j x) := by
    refine congrArg₂ cuboid (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i = j
    · subst i
      simp
    · simp [lower,ends,update_of_ne hi]
    · subst i
      simp
    · simp [upper,ends,update_of_ne hi]
  rw [h₁,h₁,h₂,h₂,hj,update_self]
  simp only [ite_true,Bool.false_eq_true,ite_false,tube]
  ring

theorem band_shift (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q : ℤ) (l r v : Site) (σ : Ω) :
    band e t j p q l r (StatisticalMechanics.shift v σ) =
      band e (v+t) j (v j+p) (v j+q) (v+l) (v+r) σ := by
  rw [band_wedge,band_wedge,wedge_shift]
  have hu (x : Site) (y : ℤ) : v + update x j y = update (v+x) j (v j+y) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [update_of_ne hi]
  rw [hu,hu,hu]

theorem plate_shift (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q : ℤ) (l r : Site) (x : ℤ) (v : Site)
    (σ : Ω) : plate e t j p q l r x (StatisticalMechanics.shift v σ) =
      plate e (v+t) j (v j+p) (v j+q) (v+l) (v+r) (v j+x) σ := by
  simp only [plate,band_shift]

/-- Cuts add up over the cells of the plane. -/
theorem plate_cells (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q x : ℤ) (φ : Fin 3 → ℤ → ℤ) {a b : Site}
    (hab : ∀ i, a i ≤ b i) (hj : a j = b j) (σ : Ω) :
    ∑ u ∈ cells a b, plate e t j p q (fun i => φ i (u i)) (fun i => φ i (u i+1)) x σ =
      plate e t j p q (fun i => φ i (a i)) (fun i => φ i (b i+1)) x σ := by
  have hb (p q : ℤ) : ∑ u ∈ cells a b, band e t j p q (fun i => φ i (u i)) (fun i => φ i (u i+1)) σ =
      band e t j p q (fun i => φ i (a i)) (fun i => φ i (b i+1)) σ := by
    let ψ : Fin 3 → ℤ → ℤ := fun i y => if i = j then (if y = a j then p else q) else φ i y
    have h := wedge_cells (update e j true) ψ (update t j q) (a := a) (b := b) (fun i => by
      have := hab i; omega) σ
    have h₁ (u : Site) (hu : u j = a j) : (fun i => ψ i (u i)) = update (fun i => φ i (u i)) j p := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [ψ,hu]
      · simp [ψ,hi]
    have h₂ (u : Site) (hu : u j = a j) : (fun i => ψ i (u i+1)) = update (fun i => φ i (u i+1)) j q := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [ψ,hu]
      · simp [ψ,hi]
    rw [h₁ a rfl,h₂ b hj.symm] at h
    rw [band_wedge]
    refine (sum_congr rfl fun u hu => ?_).trans h
    have hu' : u j = a j := by
      have := mem_cells.mp hu j
      omega
    rw [band_wedge,h₁ u hu',h₂ u hu']
  simp only [plate,sum_sub_distrib,hb]

theorem supported_plate {e : Fin 3 → Bool} {t l r : Site} {j : Fin 3} {p q x : ℤ} {R : ℕ}
    (ht : ∀ i, -(R:ℤ) ≤ t i ∧ t i ≤ R) (hl : ∀ i, -(R:ℤ) ≤ l i ∧ l i ≤ R)
    (hr : ∀ i, -(R:ℤ) ≤ r i ∧ r i ≤ R) (hp : -(R:ℤ) ≤ p ∧ p ≤ R) (hq : -(R:ℤ) ≤ q ∧ q ≤ R)
    (hx : -(R:ℤ) ≤ x ∧ x ≤ R) : Supported R (plate e t j p q l r x) := by
  have hb {p q : ℤ} (hp : -(R:ℤ) ≤ p ∧ p ≤ R) (hq : -(R:ℤ) ≤ q ∧ q ≤ R) :
      Supported R (band e t j p q l r) := by
    have he : band e t j p q l r = wedge (update e j true) (update l j p) (update r j q) (update t j q) :=
      funext (band_wedge e t j p q l r)
    rw [he]
    refine supported_wedge fun i => ?_
    by_cases hi : i = j
    · subst i
      simp only [update_self]
      exact ⟨hp,hq,hq⟩
    · simp only [update_of_ne hi]
      exact ⟨hl i,hr i,ht i⟩
  exact ((hb hp hq).sub (hb hp hx)).sub (hb hx hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
