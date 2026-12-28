module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Point.Packet

/-! A third spin inserted on an annulus outside the two split spins. The
normalization of the signed face sum is fixed by its four-point profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

def triple (z p : Point 2) : Config 2 3 := Fin.cons z ![p, -p]

def labels (i a : Fin 2) : Fin 3 → Fin 2 := Fin.cons i ![a, a]

def packet (G : ScalarStressKernel 2 (Fin 2)) (Δ B q : ℝ) (A : Tensor)
    (i : Fin 2) (z : Point 2) : Space G Δ :=
  ∑ d : Index, coefficient Δ B q A d •
    state G Δ (labels i (color d)) (triple z (q • dir d))

/-- The marked spin stays in the shell outside the stress pair. -/
def Shell (z : Point 2) : Prop := 1/8 ≤ radius z ∧ radius z ≤ 1/2

theorem Shell.ne (hz : Shell z) : z ≠ 0 := by
  rintro rfl
  have h := hz.1
  norm_num [radius] at h

theorem triple_good (hz : Shell z) (hq : 0 < q) (hq' : q < 1/16) (d : Index) :
    Good (triple z (q • dir d)) := by
  have hn := smul_ne_zero hq.ne' (dir_ne d)
  have hlt : radius (q • dir d) < radius z := by
    rw [radius_face hq]
    linarith [hz.1]
  refine ⟨Geometry.injective_three (fun he => hlt.ne (congrArg radius he.symm)) (fun he => ?_)
    (fun he => hn (neg_eq_self.mp he.symm)), fun j => ?_, fun j => ?_⟩
  · exact hlt.ne ((Geometry.radius_neg _).symm.trans (congrArg radius he.symm))
  · fin_cases j <;> simp [triple, hn, hz.ne]
  · fin_cases j <;> simp [triple, Geometry.radius_neg, radius_face hq] <;> linarith [hz.2]

/-- It suffices to insert one spin outside a radially contracted two-letter word. -/
def Buffered (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, Shell z →
    ∀ (i : Fin 2) (w : Index → Word) (c : Index → ℝ), (∀ j, (w j).length = 2) →
    ‖∑ j, c j • state G Δ (Fin.cons i (w j).label)
      (Fin.cons z ((1/16:ℝ) • (w j).point))‖ ≤ C * ‖∑ j, c j • vector G Δ (w j)‖

private theorem face_buffer (hh : 0 < 16*q) (hh' : 16*q < 1) (d : Index) (z : Point 2) :
    Fin.cons z ((1/16:ℝ) • (face hh hh' d).point) = triple z (q • dir d) := by
  change (Fin.cons z ((1/16:ℝ) • ![(16*q) • dir d, -((16*q) • dir d)]) : Config 2 3) = _
  funext j
  fin_cases j <;> simp [triple, smul_neg, smul_smul]

private theorem buffered_packet (hh : 0 < 16*q) (hh' : 16*q < 1)
    (A : Tensor) (i : Fin 2) (z : Point 2) :
    ∑ j, coefficient Δ B (16*q) A j • state G Δ
      (Fin.cons i (face hh hh' j).label) (Fin.cons z ((1/16:ℝ) • (face hh hh' j).point)) =
        (16:ℝ) ^ (2 * Δ - 3) • packet G Δ B q A i z := by
  rw [packet, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  erw [face_buffer hh hh' d z, coefficient, coefficient,
    amplitude_mul Δ B (by norm_num : 0 < (16:ℝ)) (by linarith : 0 < q), mul_assoc]
  rw [smul_smul ((16:ℝ) ^ (2 * Δ - 3))]
  rfl

theorem packet_bound (hc : G.IsConformal (fun _ => Δ)) (hb : Buffered G Δ) (A : Tensor)
    (hp : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ (i : Fin 2) (z : Point 2),
      Shell z → ‖packet G Δ B q A i z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := hb
  let M := ‖Shear.stressState G Δ B A‖ + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hd : 0 < (16:ℝ) ^ (2 * Δ - 3) := by positivity
  refine ⟨C*M / (16:ℝ) ^ (2 * Δ - 3), by positivity, ?_⟩
  have hlim := (Shear.strong_split hc A hp).norm.comp
    (tendsto_width (by norm_num : (0:ℝ) < 16))
  filter_upwards [self_mem_nhdsWithin, narrow_width (by norm_num : (0:ℝ) < 16),
    hlim.eventually_lt_const (show ‖Shear.stressState G Δ B A‖ < M from
      lt_add_one _)] with q hq hq' hmq i z hz
  have hq16 := mul_pos (by norm_num : (0:ℝ) < 16) (show 0 < q from hq)
  have he := hb z hz i (face hq16 hq') (coefficient Δ B (16*q) A) (fun _ => rfl)
  rw [buffered_packet hq16 hq', norm_smul, Real.norm_eq_abs, abs_of_pos hd] at he
  change ‖Shear.splitState G Δ B (16*q) A‖ < M at hmq
  rw [Shear.splitState, dite_eq_left (And.intro hq16 hq')] at hmq
  rw [le_div_iff₀ hd, mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left hmq.le hC.le)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
