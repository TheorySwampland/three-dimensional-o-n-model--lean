module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite physical information on separated probes

The observation in the second patch may extend to the edge of the
entire finite layer. Only the first patch has a prescribed diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Kosaki Mutual PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y : VonNeumannAlgebra H}

open Sweep

variable {l : Filter ℕ} {A C : Patch} {R d : ℝ}

theorem Patch.limit (i n : ℕ) (hd : Disjoint (A i n) (C i n))
    (ha : A i n ⊆ Plane.layer n) (hc : C i n ⊆ Plane.layer n) :
    Tendsto (fun k => A.cost C (i,n,k)) atTop
      (𝓝 (Partition.info (Plane.record n) ∅ (A i n) (C i n))) := by
  refine (Plane.tendsto_info n ∅ (A i n) (C i n)).congr ?_
  intro k
  have hi := Plane.block_mono (le_refl k) (Finset.union_subset ha hc)
  rw [Plane.block_union] at hi
  rw [Patch.cost_of_disjoint i n k hd,← Mutual.cmi_finiteEntropy_eq_info _ _
    (Plane.block_disjoint k hd) hi]
  rw [Partition.info,cmi,Finset.union_empty,Finset.empty_union,
    Plane.stage_empty _ _ ha,Plane.stage_empty _ _ hc,Plane.stage_empty _ _ (Finset.empty_subset _),
    Plane.stage_empty _ _ (Finset.union_subset ha hc)]
  simp only [cmi,Finset.union_empty,Finset.empty_union,Plane.block_empty,Plane.block_union]

theorem finite [l.NeBot] {N : ℕ → ℝ} {a : ℕ → Finset Sweep.Site}
    (hΩ : ‖Ω‖ = 1) (hN : Tendsto N l atTop) (hd : 0 < d)
    (ω : ℕ → Circle × ℂ)
    (ha : ∀ᶠ i in l, ∀ x ∈ a i, ‖position (ω i) x‖ ≤ N i * R)
    (hc : ∀ᶠ i in l, ∀ᶠ n in atTop, C i n ⊆ Plane.layer n ∧
      ∀ x ∈ a i, ∀ y ∈ C i n, N i*d ≤ ‖position (ω i) x - position (ω i) y‖)
    (h : Strong (mesh l) (Patch.joint (fun i _ => a i) C) Ω X P) : FiniteInfo Ω X P := by
  obtain ⟨D,c,_,_,he⟩ := Rim.Region.estimate (show (0:ℝ) < 1 by norm_num)
  let r := max d R
  have hdr : d ≤ r := le_max_left ..
  apply h.finite (Patch.positive _ _) (Patch.normalized _ _) hΩ (C := c*(r/d)^2+1)
  apply eventually_mesh.mpr
  filter_upwards [ha,hc,hN.eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_ge_atTop (D/d))] with i hi hi' h₀ hD
  have h₁ := mul_pos h₀ hd
  have h₂ := mul_le_mul_of_nonneg_left hdr h₀.le
  have h₃ := (div_le_iff₀ hd).mp hD
  filter_upwards [Plane.Limit.eventually_layer (a i),hi',
    he _ _ h₁ h₃ h₂ 0 (ω i) (a i)] with n hn hn' hb
  have hs : Disjoint (a i) (C i n) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hz := hn'.2 x hx x hy
    rw [sub_self,norm_zero] at hz
    exact h₁.not_ge hz
  have hm := hb (a i) (C i n) ∅ (Finset.Subset.refl _) hn'.1 (Finset.empty_subset _)
    (by simp) (by simp) (by
      intro x hx
      rw [sub_zero]
      exact (hi x hx).trans ((mul_le_mul_of_nonneg_left (show R ≤ r from le_max_right ..)
        h₀.le).trans (by linarith only [h₂,h₁]))) (by
      intro x hx y hy
      refine le_trans ?_ (hn'.2 x hx y hy)
      unfold Rim.gap Rim.ρ
      linarith only [h₁])
  rw [mul_div_mul_left _ _ h₀.ne'] at hm
  exact ((Patch.limit (A := fun i _ => a i) (C := C) i n hs hn hn'.1).eventually_lt_const
    (hm.trans_lt (lt_add_one _))).mono fun _ hk => hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
