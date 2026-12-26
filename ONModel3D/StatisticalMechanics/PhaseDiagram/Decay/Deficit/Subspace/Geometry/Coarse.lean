module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Count

/-! The assembled frame obeys the width, support, orthogonality and count hypotheses of screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Filter

variable {A ε b e D : ℝ} {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

namespace Mesh

variable (M : Mesh A R r p ε)

/-- Numbering the ordinary layers and the additional surface. -/
def label : M.Part ≃ Fin (Fintype.card M.Part) := Fintype.equivFin _

def width (i : Fin (Fintype.card M.Part)) : ℝ := (M.height (M.label.symm i):ℝ) / R

def spacing (i : Fin (Fintype.card M.Part)) : ℝ := (M.edge (M.label.symm i):ℝ) / R

theorem number_le (hD : 6 / Real.log 2 ≤ D) : (Fintype.card M.Part : ℝ) ≤ D * Real.log r := by
  rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact M.number.trans (mul_le_mul_of_nonneg_right hD (Real.log_nonneg
    (cast_one M.scales.r_pos)))

theorem width_ge (hD : A+2 ≤ D) (i) : (r:ℝ)^(-D) ≤ M.width i := by
  have hr := (Nat.cast_pos (α := ℝ)).mpr M.scales.r_pos
  have hR := (Nat.cast_pos (α := ℝ)).mpr M.scales.radius
  have hw := (Nat.cast_pos (α := ℝ)).mpr (M.height_pos (M.label.symm i))
  rw [Real.rpow_neg hr.le, width, ← inv_div]
  exact inv_anti₀ (by positivity) ((M.ratio_le _).trans (exp_mono M.scales.r_pos hD))

/-- The gain from reducing the cell side below the depth. -/
def Refined : Prop := 8 ≤ ((R:ℝ)/M.W)^ε

theorem refinement (hA : 10 ≤ A) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ {R : ℕ} {p : ℤ} (M : Mesh A R r p ε), M.Refined := by
  filter_upwards [exp_const 8 (mul_pos (show 0 < A-3 by linarith) hε)] with r h R p M
  rw [Real.rpow_mul (Nat.cast_nonneg r)] at h
  exact h.trans (Real.rpow_le_rpow (by positivity) M.scales.ratio_ge hε.le)

variable {M}

theorem Refined.height (h : M.Refined) (i) : 8 ≤ ((R:ℝ)/M.height i)^ε :=
  h.trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (M.height_pos i))
      (Nat.cast_le.mpr (M.heights i).2)) M.positive.le)

theorem Refined.side (h : M.Refined) (l) (hd : M.d l ≠ 1) : 8 * M.d l ≤ M.w l := by
  have hw : (0:ℝ) < M.w l := Nat.cast_pos.mpr (M.width_pos l)
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have ht : 8 ≤ ((R:ℝ)/M.w l)^ε := h.height (some l)
  have hu := M.side_small l hd
  rw [ideal, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hu
  have : (8:ℝ) * M.d l ≤ M.w l :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans ((mul_comm _ _).trans_le hu)
  exact_mod_cast this

theorem Refined.spacing_ge (h : M.Refined) (he : 2*ε ≤ e) (i) :
    (M.width i) ^ (1+e) ≤ M.spacing i := by
  let j := M.label.symm i
  have hw : (0:ℝ) < M.height j := Nat.cast_pos.mpr (M.height_pos j)
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have hu : 2 ≤ ((R:ℝ)/M.height j)^ε := (by norm_num : (2:ℝ) ≤ 8).trans (h.height j)
  have h₁ : ((M.height j:ℝ)/R)^ε ≤ 1/2 := by
    rw [← inv_div, Real.inv_rpow (by positivity), one_div]
    exact inv_anti₀ (by norm_num) hu
  have h₂ : ((M.height j:ℝ)/R)^(1+ε) ≤ 2 * M.spacing i := by
    rw [← ideal_eq M.scales.radius (M.height_pos j)]
    exact (div_le_div_of_nonneg_right (M.ideal_upper j) hR.le).trans_eq (mul_div_assoc _ _ _)
  calc M.width i ^ (1+e) ≤ ((M.height j:ℝ)/R)^(1+ε+ε) := by
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hw hR)
          ((div_le_one hR).mpr (Nat.cast_le.mpr (M.height_le j))) (by linarith)
    _ ≤ 2 * M.spacing i * (1/2) := by
        rw [Real.rpow_add (by positivity)]
        exact mul_le_mul h₂ h₁ (by positivity) (by unfold spacing; positivity)
    _ = _ := by ring

end Mesh

namespace Basis

variable (P : Basis M k b)

def layer (a : P.Index) := M.label a.1

theorem card_layer (j : Fin (Fintype.card M.Part)) :
    #{a | P.layer a = j} = P.n (M.label.symm j) := by
  classical
  obtain ⟨i, rfl⟩ := M.label.surjective j
  rw [M.label.symm_apply_apply]
  have he : #{a | P.layer a = M.label i} =
      #(univ : Finset (Fin (P.n i))) := by
    refine (card_bij (fun a _ => (⟨i,a⟩ : P.Index)) (fun _ _ => mem_filter.mpr
      ⟨mem_univ _, rfl⟩) (fun _ _ _ _ h => by simpa using h) ?_).symm
    rintro ⟨j, a⟩ ha
    have : j = i := M.label.injective (mem_filter.mp ha).2
    subst j
    exact ⟨a, mem_univ _, rfl⟩
  simpa using he

theorem overlap (j : Fin (Fintype.card M.Part)) (x : Site) :
    (#{a | P.layer a = j ∧ P.vec a x ≠ 0} : ℝ) ≤ b := by
  classical
  obtain ⟨i, rfl⟩ := M.label.surjective j
  have he : #{a | P.layer a = M.label i ∧ P.vec a x ≠ 0} =
      #{a | P.v i a x ≠ 0} := by
    refine (card_bij (fun a _ => (⟨i,a⟩ : P.Index)) (fun a ha =>
      mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => by simpa using h) ?_).symm
    rintro ⟨j, a⟩ ha
    have : j = i := M.label.injective (mem_filter.mp ha).2.1
    subst j
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩, rfl⟩
  rw [he]
  exact (P.frame i).overlap x

theorem coarse (h : M.Refined) (he : 2*ε ≤ e) (hD : A+2 ≤ D) (hb : 75*b ≤ D) :
    Coarse M.whole R r D e (Fintype.card M.Part) P.Index P.onSites P.layer M.width M.spacing := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have hD₂ : 2 ≤ D := by linarith [M.scales.large]
  have hs (i) : M.spacing i * R = (M.edge (M.label.symm i):ℝ) := div_mul_cancel₀ _ hr.ne'
  refine ⟨M.width_ge hD, fun i => (div_le_one hr).mpr (Nat.cast_le.mpr (M.height_le _)),
    fun i => ⟨div_le_div_of_nonneg_right (cast_one (M.edges _).1) hr.le,
      h.spacing_ge he i⟩, fun i => le_max_of_le_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (M.edges _).2) hr.le), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a => (sum_coe_sort M.whole fun x => P.vec a x ^ 2).trans (P.coordinates.unit a)
  · exact fun a a' haa => (sum_coe_sort M.whole fun x => P.vec a x * P.vec a' x).trans
      (P.coordinates.orthogonal a a' haa)
  · intro i
    refine ⟨p, fun a hi x hx => ?_⟩
    have h₀ := mem_front₀.mp (M.thin _ (P.support a hx))
    rw [← hi, Mesh.width, layer, M.label.symm_apply_apply, div_mul_cancel₀ _ hr.ne']
    have h₁ : p ≤ x.val 0 := by omega
    have h₂ : (x.val 0:ℝ) ≤ (p:ℝ) + 2*M.height a.1 := by exact_mod_cast h₀.2.1
    exact ⟨by exact_mod_cast h₁, h₂.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD₂ (Nat.cast_nonneg _)))⟩
  · intro a
    obtain ⟨y, _, hy⟩ := (P.frame a.1).support a.2
    let z := fun c => origin p c + M.edge a.1 * ((y c - origin p c) / M.edge a.1)
    refine ⟨z, fun x hx c => ?_⟩
    have h₀ := mem_Icc.mp (mem_filter.mp (hy x hx)).1
    have h₁ : z c ≤ x.val c := h₀.1 c
    have h₂ : x.val c ≤ z c + M.edge a.1 := by
      have hj : x.val c ≤ z c + ((M.edge a.1:ℤ)-1) := h₀.2 c
      omega
    rw [hs, layer, M.label.symm_apply_apply]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · exact fun x i => (P.overlap i x).trans (by linarith [P.bound])
  · intro i
    rw [P.card_layer i]
    exact (P.coarse_count _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity))

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
