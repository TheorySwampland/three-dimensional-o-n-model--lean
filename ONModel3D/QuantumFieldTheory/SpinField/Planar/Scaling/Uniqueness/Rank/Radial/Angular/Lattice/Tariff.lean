module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Mesh
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local discounts on each table bound a complete signed word.
No injectivity of the sites on the discrete mesh is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

namespace Mesh

variable (r : Mesh ν K Δ α)

theorem word_nonneg (k : ℕ) (q : Fin n → Bool) (z : Config 2 n) :
    0 ≤ r.word k q z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (mass_nonneg ..) (r.pos k).le)
    (r.active.corr_nonneg _)

theorem tariff {L : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ (z : Config 2 n) (d : Fin n → ℝ),
      Function.Injective z → Sized α M z d → (∀ i, mass Δ (z i) ≤ L) →
      ∀ q : Fin n → Bool, r.word k q z ≤ B * (∏ j, d j)⁻¹ := by
  obtain ⟨C,hC,hc⟩ := r.control
  let D := L*L*C*M
  have hd : 0 ≤ D := by unfold D; positivity
  let R := 1 + n*D
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R^n,pow_pos (zero_lt_one.trans_le hr) _,?_⟩
  filter_upwards [hc] with k hk
  intro z d hz hb hl q
  let b j := d j * (mass Δ (z j) * r.unit k)
  have hn (j) : 0 ≤ b j :=
    mul_nonneg (hb.pos j).le (mul_nonneg (mass_nonneg ..) (r.pos k).le)
  have hslot (i j) : (if q i = q j then 0 else b i*b j*twoPoint ν
      (r.sites k (z i) - r.sites k (z j))) ≤ D := by
    split
    · exact hd
    rename_i hij
    have hn' : i ≠ j := mt (congrArg q) hij
    have hm₁ := mass_nonneg Δ (z i)
    have hm₂ := mass_nonneg Δ (z j)
    have hi := (hb.pos i).le
    have hj := (hb.pos j).le
    calc
      _ = mass Δ (z i) * mass Δ (z j) * (d i * d j) *
          (r.unit k * r.unit k * twoPoint ν (r.sites k (z i) - r.sites k (z j))) := by
        unfold b
        ring
      _ ≤ mass Δ (z i) * mass Δ (z j) * (d i * d j) * (C * gap α (z i) (z j)) :=
        mul_le_mul_of_nonneg_left (hk _ _ (hz.ne hn')) (by positivity)
      _ = mass Δ (z i) * mass Δ (z j) * C * (d i * d j * gap α (z i) (z j)) := by ring
      _ ≤ L * L * C * M := by
        have hg := zero_le_one.trans (gap_one α (z i) (z j))
        gcongr
        · exact hl i
        · exact hl j
        exact hb.pair i j hn'
  have hs := lattice r.active q (r.sites k ∘ z) hn hr fun i =>
    (Finset.sum_le_sum fun j _ => hslot i j).trans (show (∑ _ : Fin n, D) ≤ R by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact le_add_of_nonneg_left zero_le_one)
  rw [Fintype.card_fin] at hs
  rw [← div_eq_mul_inv,le_div_iff₀ (Finset.prod_pos fun i _ => hb.pos i),mul_comm]
  simpa only [word,b,Finset.prod_mul_distrib,mul_assoc] using hs

end Mesh

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
