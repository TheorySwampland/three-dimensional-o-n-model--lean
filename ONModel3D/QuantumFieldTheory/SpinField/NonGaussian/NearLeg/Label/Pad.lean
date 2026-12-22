module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Ginibre
import Mathlib.Tactic.Abel

/-! The fixed auxiliary dipoles have at least half of their product
mass. Use the ordinary Ginibre step with the actual two-point functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory Dipole Bridge.Arm
open Dipole.Label (Slot reading reading_pair reading_fixed lower_step avg_fixed atSites)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Domain} {x a b : Site}
    {f : Site → Site} {A δ ε : ℝ} {M : ℕ} {Y : List Site}

structure Small (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Domain) (f : Site → Site)
    (A δ : ℝ) : Prop where
  choice : Choice D f
  pos : 0 < A
  small : δ ≤ 1
  diag : ∀ x ∈ D.centers, twoPoint ν (f x-x) = A
  cross : ∀ x ∈ D.centers, ∀ y ∈ D.centers, x ≠ y →
    ∀ u v, D.zone x u → D.zone y v → twoPoint ν (u-v) ≤ δ*A

def previous (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Site → Site) (Y : List Site) :=
  corr ν (labels (Y.map f) / labels Y)

private theorem fixed (hν : IsFreeBoundaryState betaChi ν) (a b : Site) :
    reading ν 0 1 [.fixed a] [.fixed b] = twoPoint ν (a-b) := by
  rw [reading_pair hν,avg_fixed,avg_fixed]

private theorem add_pair (hν : IsFreeBoundaryState betaChi ν) (h : Small ν D f A δ)
    (he : ∀ j : ℕ, j ≤ M → j * ((j.factorial:ℝ) * δ) ≤ ε)
    (hl : Y.length ≤ M) (hx : x ∈ D.centers)
    (hy : ∀ y ∈ Y, y ∈ D.centers) (hn : x ∉ Y)
    (ha : D.zone x a) (hb : D.zone x b) (hd : twoPoint ν (a-b) = A) :
    previous ν f Y * A ≤ corr ν (labels (a::Y.map f) / labels (b::Y)) +
      ε * A^(Y.length+1) := by
  have hv : δ*A ≤ A := mul_le_of_le_one_left h.pos.le h.small
  have ht := lower_step hν (s := 0) (d := δ*A) h.pos.le (.fixed a) (.fixed b)
    ((Y.map f).map Slot.fixed) (Y.map Slot.fixed) (by simp)
    (by
      intro u hu v hw
      obtain ⟨_,hu',rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hu'
      have hc := hy y hy'
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [fixed hν]
        exact (h.cross y hc x hx (fun heq => hn (heq ▸ hy')) _ _ (h.choice _ hc).1 ha).trans hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      rw [fixed hν]
      rcases eq_or_ne y z with rfl | hne
      · exact (h.diag _ hc).le
      exact (h.cross y hc z (hy _ hz) hne _ _ (h.choice _ hc).1 (D.self _ (hy _ hz))).trans hv)
    (by
      intro u hu
      obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hu
      rw [fixed hν]
      exact h.cross x hx y (hy _ hy') (fun heq => hn (heq.symm ▸ hy')) _ _ hb (D.self _ (hy _ hy')))
  rw [fixed hν,hd,reading_fixed,one_mul,List.length_map,
    ← List.map_cons,← List.map_cons,reading_fixed,one_mul] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (he _ hl) (pow_nonneg h.pos.le _))
  rw [pow_succ]
  ring

private theorem pad_count (hν : IsFreeBoundaryState betaChi ν) (h : Small ν D f A δ)
    (he : ∀ j : ℕ, j ≤ M → j * ((j.factorial:ℝ) * δ) ≤ ε)
    (hl : Y.length ≤ M) (hy : ∀ y ∈ Y, y ∈ D.centers) (hn : Y.Nodup) :
    A^Y.length ≤ previous ν f Y + ε * Y.length * A^Y.length := by
  induction Y with
  | nil => simp [previous]
  | cons x Y ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have ht := hy x List.mem_cons_self
    have hp (y) (h) := hy y (List.mem_cons_of_mem _ h)
    have hl' := (Nat.le_succ _).trans hl
    have hu := add_pair hν h he hl' ht hp hx (h.choice x ht).1 (D.self x ht) (h.diag x ht)
    have hv := mul_le_mul_of_nonneg_right (ih hl' hp hs) h.pos.le
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    change _ ≤ corr ν (labels (f x::Y.map f) / labels (x::Y)) + _
    rw [pow_succ] at hu
    linarith only [hu,hv]

theorem pad_lower (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {D f A}, Small ν D f A δ →
      ∀ x Y, (x::Y).Nodup → (∀ z ∈ x::Y, z ∈ D.centers) → Y.length ≤ M →
        A^(Y.length+1)/2 ≤ pad ν f x Y := by
  let ε := 1 / (2*((M:ℝ)+1))
  let δ := min 1 (ε / (((M:ℝ)+1)*M.factorial))
  have he : 0 < ε := by unfold ε; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hb (j : ℕ) (hj : j ≤ M) : j * ((j.factorial:ℝ) * δ) ≤ ε := by
    have hp : 0 < ((M:ℝ)+1)*M.factorial := by positivity
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_le.mpr (Nat.factorial_le hj)) (by positivity) (by positivity)) hd.le).trans ?_
    exact (le_div_iff₀' hp).mp (min_le_right _ _)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  intro D f A h x Y hn hs hl
  obtain ⟨hx,hy⟩ := List.nodup_cons.mp hn
  have h₁ := hs x List.mem_cons_self
  have h₂ (y) (h) := hs y (List.mem_cons_of_mem _ h)
  have ht : twoPoint ν (-(f x-x)) = twoPoint ν (f x-x) :=
    StatisticalMechanics.PhaseDiagram.spinTwoPoint_neg (Threshold.state_of_free hν).stationary _
  rw [neg_sub,h.diag x h₁] at ht
  have hu := add_pair hν h hb hl h₁ h₂ hx (D.self _ h₁) (h.choice _ h₁).1 ht
  have hv := mul_le_mul_of_nonneg_right (pad_count hν h hb hl h₂ hy) h.pos.le
  have he' : ε * ((Y.length:ℝ)+1) ≤ 1/2 := by
    unfold ε
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [(Nat.cast_le.mpr hl : (Y.length:ℝ) ≤ M)]
  have hw := mul_le_mul_of_nonneg_right he' (pow_nonneg h.pos.le (Y.length+1))
  have hf : pad ν f x Y = corr ν (labels (x::Y.map f) / labels (f x::Y)) := by
    simp only [pad,atSites,labels_cons,labels_nil,mul_one]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [hf,pow_succ]
  rw [pow_succ] at hu hw
  linarith only [hu,hv,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
