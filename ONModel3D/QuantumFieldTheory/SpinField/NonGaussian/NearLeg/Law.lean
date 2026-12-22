module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Round the joint vector of marks down on a finite mesh. Its law
gives a positive linear functional on all functions of the finite vector.
This does not require independence of marks, or a discrete path law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

open Filter MeasureTheory Critical.AmplitudeGrid
open scoped unitInterval Topology

variable {Ω : Type*} [MeasurableSpace Ω] {A : Finset Site} {m R : ℕ} {B ρ : ℝ}
  {w : Site → Ω → ℝ} {μ : Measure Ω}

structure MarkedLaw (μ : Measure Ω) (w : Site → Ω → ℝ)
    (A : Finset Site) (m R : ℕ) (ρ B : ℝ) : Prop where
  measurable : ∀ x ∈ A, Measurable (w x)
  bound : ∀ x ∈ A, ∀ s, w x s ∈ Set.Icc (0:ℝ) 1
  single : ∀ x ∈ A, (∫ s, (w x s)^m ∂μ) ≤ B
  apart : ∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ t : Fin m → Site, (∀ i, t i ∈ A) →
    Pairwise (fun i j => (l : ℝ) ≤ dist (t i) (t j)) →
    (∫ s, ∏ i, w (t i) s ∂μ) ≤ B * ((l : ℝ)^(-ρ))^m

namespace MarkedLaw

def round (h : MarkedLaw μ w A m R ρ B) (n : ℕ) (s : Ω) (x : A) : Grid n :=
  index n ⟨w x.val s,h.bound x.val x.property s⟩

theorem measurable_round (h : MarkedLaw μ w A m R ρ B) (n : ℕ) :
    Measurable (h.round n) :=
  Measurable.of_eval fun x => (measurable_index n).comp
    ((h.measurable x.val x.property).subtype_mk (h := h.bound x.val x.property))

def read (A : Finset Site) (n : ℕ) (x : Site) (u : A → Grid n) : ℝ :=
  if hx : x ∈ A then (level n (u ⟨x,hx⟩)).val else 0

theorem read_mem (n : ℕ) {x : Site} (hx : x ∈ A) (u : A → Grid n) :
    read A n x u ∈ Set.Icc (0:ℝ) 1 := by
  rw [read,dite_eq_left hx]
  exact (level n _).property

theorem read_le (h : MarkedLaw μ w A m R ρ B) (n : ℕ) {x : Site} (hx : x ∈ A) (s : Ω) :
    read A n x (h.round n s) ≤ w x s := by
  rw [read,dite_eq_left hx]
  simp only [round,level,index_val]
  exact (div_le_iff₀' (by positivity)).mpr
    (Nat.floor_le (mul_nonneg (by positivity) (h.bound x hx s).1))

theorem read_tendsto (h : MarkedLaw μ w A m R ρ B) {x : Site} (hx : x ∈ A) (s : Ω) :
    Tendsto (fun n => read A n x (h.round n s)) atTop (𝓝 (w x s)) := by
  simp only [read,dite_eq_left hx,round]
  exact (tendsto_subtype_rng.mp (tendsto_level ⟨w x s,h.bound x hx s⟩))

variable [IsFiniteMeasure μ]

def average (h : MarkedLaw μ w A m R ρ B) (n : ℕ) : ((A → Grid n) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ u, F u ∂μ.map (h.round n)
  map_add' _ _ := integral_add Integrable.of_finite Integrable.of_finite
  map_smul' a F := integral_smul a F

theorem average_mono (h : MarkedLaw μ w A m R ρ B) (n : ℕ) : Monotone (h.average n) :=
  fun _ _ hle => integral_mono Integrable.of_finite Integrable.of_finite hle

theorem average_eq (h : MarkedLaw μ w A m R ρ B) (n : ℕ) (F : (A → Grid n) → ℝ) :
    h.average n F = ∫ s, F (h.round n s) ∂μ :=
  integral_map (h.measurable_round n).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable

private theorem compare (h : MarkedLaw μ w A m R ρ B) (n : ℕ)
    {F : (A → Grid n) → ℝ} {g : Ω → ℝ} (hg : Measurable g)
    (hF : ∀ u, 0 ≤ F u) (hle : ∀ s, F (h.round n s) ≤ g s) (hu : ∀ s, g s ≤ 1) :
    h.average n F ≤ ∫ s, g s ∂μ := by
  rw [h.average_eq]
  have hi : Integrable g μ := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg ((hF _).trans (hle s))]
    exact hu s
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => hF _) hi
    (Eventually.of_forall hle)

theorem rounded (h : MarkedLaw μ w A m R ρ B) (n : ℕ) :
    Marked (h.average n) (read A n) A m R ρ B := by
  refine ⟨fun _ hx u => (read_mem n hx u).1,?_,?_⟩
  · intro x hx
    refine le_trans (h.compare n ((h.measurable x hx).pow_const m) ?_ ?_ ?_) (h.single x hx)
    · exact fun u => pow_nonneg (read_mem n hx u).1 _
    · exact fun s => pow_le_pow_left₀ (read_mem n hx _).1 (h.read_le n hx s) m
    · exact fun s => pow_le_one₀ (h.bound x hx s).1 (h.bound x hx s).2
  · intro l hl hr t ht hs
    have hmeas := Finset.measurable_prod Finset.univ
      (f := fun i => w (t i)) fun i _ => h.measurable _ (ht i)
    refine le_trans (h.compare n hmeas ?_ ?_ ?_) (h.apart l hl hr t ht hs)
    · intro u
      rw [Finset.prod_apply]
      exact Finset.prod_nonneg fun i _ => (read_mem n (ht i) u).1
    · intro s
      rw [Finset.prod_apply]
      exact Finset.prod_le_prod₀ (fun i _ => (read_mem n (ht i) _).1)
        (fun i _ => h.read_le n (ht i) s)
    · intro s
      exact Finset.prod_le_one₀ (fun i _ => (h.bound _ (ht i) s).1)
        (fun i _ => (h.bound _ (ht i) s).2)

end MarkedLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
