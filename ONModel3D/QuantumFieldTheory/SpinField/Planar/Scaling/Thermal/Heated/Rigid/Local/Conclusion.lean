module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Pair

/-! The finite-ratio exclusion needs only a diagonal estimate and
one common step of negligible first difference on each annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

namespace Sequence

variable {s : Sequence ν} {δ ε : ℝ} {K : ℕ}

def Diagonal (s : Sequence ν) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
    ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i),
      t*s.n i ≤ ‖x-y‖ → ‖x-y‖ ≤ 2*(t*s.n i) → |s.ratio i x y| ≤ ε

def Difference (s : Sequence ν) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ δ > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    ∃ r : ℕ, 0 < r ∧ 2*(r:ℝ) ≤ δ*s.n i ∧
      ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), δ*s.n i ≤ ‖x-y‖ →
        ∀ j : Fin 3, |s.ratio i (x + vector j (2*r)) y - s.ratio i x y| ≤ ε * r / s.n i

theorem ratio_limit (hd : s.Diagonal) (hf : s.Difference) (hK : 1 ≤ K)
    (hδ : 0 < δ) {x y : ℕ → Site}
    (hx : ∀ᶠ i in atTop, x i ∈ box (K*s.n i) ∧ y i ∈ box (K*s.n i) ∧
      δ*s.n i ≤ ‖x i-y i‖) : Tendsto (fun i => s.ratio i (x i) (y i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨t,ht,hh⟩ := (hI.and
    (hd K hK _ (half_pos hε))).exists
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have he : 0 < ε/(24*K) := by positivity
  filter_upwards [hx,hh,hf K hK t ht.1 _ he] with i hi h₁ h₂
  obtain ⟨r,hr,hr',h⟩ := h₂
  have hn : (0:ℝ) < s.n i := Nat.cast_pos.mpr (s.pos i)
  have hg : t*s.n i ≤ ‖x i-y i‖ :=
    (mul_le_mul_of_nonneg_right ht.2.le hn.le).trans hi.2.2
  rw [Real.dist_eq,sub_zero]
  refine (path (f := fun a => s.ratio i a (y i)) hi.1 hi.2.1 (s.pos i) (mul_pos ht.1 hn)
    he hg (fun z hz => h₁ z hz _ hi.2.1) hr hr' (fun z hz => h z hz _ hi.2.1)).trans_lt ?_
  rw [Nat.cast_mul]
  have he' : ε/(24*K) * (6*((K:ℝ)*s.n i))/s.n i = ε/4 := by field_simp; norm_num
  rw [he']
  linarith only [hε]

theorem vanish (b : Insertion.Base ν S hS p) (hs : s.Bounds)
    (hd : s.Diagonal) (hf : s.Difference) (hK : 1 ≤ K)
    (hδ : 0 < δ) {x y : ℕ → Site}
    (hx : ∀ᶠ i in atTop, x i ∈ box (K*s.n i) ∧ y i ∈ box (K*s.n i) ∧
      δ*s.n i ≤ ‖x i-y i‖) :
    Tendsto (fun i => s.l i (cosine (dipole (x i) (y i))) / level (s.β i) (s.n i)^2)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := s.upper_pair b hδ
  obtain ⟨c,hp,hl⟩ := lower_pair b hs hK
  have h := (ratio_limit hd hf hK hδ hx).abs.mul_const C
  rw [abs_zero,zero_mul] at h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually_lt_const hε,s.rows b,hx,hc,hl] with i hi hr hx' hc' hl'
  have hL := L_pos hr
  have h₂ := hl' _ hx'.1 _ hx'.2.1
  have h₀ : 0 < s.pair i (x i) (y i) := (mul_pos hp (sq_pos_of_pos hL)).trans_le h₂
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt ?_ hi
  change |s.l i (cosine (dipole (x i) (y i))) / s.L i^2| ≤ _
  rw [ratio,abs_div,abs_div,abs_of_pos (sq_pos_of_pos hL),abs_of_pos h₀]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos hL) h₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc' _ _ hx'.2.2) (abs_nonneg _)

end Sequence

theorem result_of (b : Insertion.Base ν S hS p)
    (hd : ∀ s : Sequence ν, s.Bounds → s.Diagonal)
    (hf : ∀ s : Sequence ν, s.Bounds → Turn s → s.Difference) : Result ν :=
  fun s hs ht _ hK _ hδ _ _ hx =>
    Sequence.vanish b hs (hd s hs) (hf s hs ht) hK hδ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
